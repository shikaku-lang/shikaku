/* Exercise the exported ABI through the generated header. In particular,
 * a malformed request must never be mistaken for an affirmative answer. */
#include "shikaku.h"
#include <assert.h>

static void expect(ShikakuDecision d, uint32_t status, uint8_t allowed) {
    assert(d.status == status);
    assert(d.allowed == allowed);
}

int main(void) {
    assert(shikaku_abi_version() == SHIKAKU_ABI_VERSION);

    /* Both sides of false AND flag:0 are evaluated. A missing flag is
     * an error, even though the complete expression can only deny. */
    const uint8_t both[] = {'S', 'H', 'K', 1, 0, 0, 1, 0, 6, 0};
    ShikakuFacts facts = {0};
    /* A marker 02 program can have a constant true body and still
     * require a present empty view. The scalar ABI cannot supply it. */
    const uint8_t unused[] = {
        'S', 'H', 'K', 2, 1, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 1
    };
    assert(shikaku_validate(unused, sizeof unused).status == SHIKAKU_INVALID_HEADER);
    expect(shikaku_evaluate(unused, sizeof unused, facts, 1),
           SHIKAKU_INVALID_HEADER, 0);

    expect(shikaku_evaluate(both, sizeof both, facts, 2),
           SHIKAKU_BUDGET_EXCEEDED, 0);
    expect(shikaku_evaluate(both, sizeof both, facts, 3),
           SHIKAKU_MISSING_INPUT, 0);

    facts.flag_count = 1;
    expect(shikaku_evaluate(both, sizeof both, facts, 3),
           SHIKAKU_INVALID_ARGUMENT, 0);
    uint8_t flag = 255;
    facts.flags = &flag;
    expect(shikaku_evaluate(both, sizeof both, facts, 3),
           SHIKAKU_INVALID_FLAG, 0);
    flag = 1;
    expect(shikaku_evaluate(both, sizeof both, facts, 3), SHIKAKU_OK, 0);

    /* An ID is 16 bytes, not one word. The last byte of the second ID
     * matters even when the other 31 bytes are zero. */
    const uint8_t same[] = {'S', 'H', 'K', 1, 1, 0, 3, 0, 3, 1, 9, 0, 6, 0};
    ShikakuRequirements r = shikaku_validate(same, sizeof same);
    assert(r.status == SHIKAKU_OK && r.instruction_count == 5);
    assert(r.flag_count == 1 && r.id_count == 2 && r.word_count == 0);
    uint8_t ids[32] = {0};
    facts.id_count = 2;
    facts.ids = ids;
    expect(shikaku_evaluate(same, sizeof same, facts, 5), SHIKAKU_OK, 1);
    ids[31] = 1;
    expect(shikaku_evaluate(same, sizeof same, facts, 5), SHIKAKU_OK, 0);

    /* Load bit 63 from the host and test it against a little-endian
     * literal. With 1,020 negations this fits the instruction budget
     * but exceeds the old fixed-width byte limit. */
    uint64_t mask = UINT64_C(1) << 63;
    facts.words = &mask;
    facts.word_count = 1;
    uint8_t wide[18 + 2 * 1020] = {
        'S', 'H', 'K', 1, 2, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 128, 15, 1
    };
    for (size_t i = 18; i < sizeof wide; i += 2) {
        wide[i] = 5;
    }
    r = shikaku_validate(wide, sizeof wide);
    assert(r.status == SHIKAKU_OK && r.instruction_count == 1023);
    expect(shikaku_evaluate(wide, sizeof wide, facts, 1023), SHIKAKU_OK, 1);
    assert(shikaku_validate(wide, 14).status == SHIKAKU_TRUNCATED_INSTRUCTION);

    /* Validate every call. A previous inspection grants no authority
     * to substitute a different, partial program. */
    r = shikaku_validate(same, sizeof same - 1);
    assert(r.status == SHIKAKU_TRUNCATED_INSTRUCTION);
    assert(r.instruction_count == 0 && r.stack_depth == 0);
    assert(r.word_count == 0 && r.flag_count == 0 && r.id_count == 0);
    expect(shikaku_evaluate(same, sizeof same - 1, facts, 0),
           SHIKAKU_TRUNCATED_INSTRUCTION, 0);
    assert(shikaku_validate(NULL, 0).status == SHIKAKU_INVALID_HEADER);
    assert(shikaku_validate(NULL, 1).status == SHIKAKU_INVALID_ARGUMENT);
    assert(shikaku_validate(NULL, SIZE_MAX).status == SHIKAKU_TOO_LONG);
    return 0;
}
