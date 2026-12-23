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
