/* Check a grant on either side of its expiration. Build from rust/ as
 * described in FFI.md. The host owns all buffers for each call. */
#include "shikaku.h"
#include <stdio.h>

int main(void) {
    if (shikaku_abi_version() != SHIKAKU_ABI_VERSION) {
        return 1;
    }

    /* The four instructions load the start, lifetime, and current tick,
     * then test the half-open interval [start, start + lifetime). */
    static const uint8_t grant[] = {'S', 'H', 'K', 1, 2, 0, 2, 1, 2, 2, 12, 0};
    const ShikakuRequirements r = shikaku_validate(grant, sizeof grant);
    if (r.status != SHIKAKU_OK || r.instruction_count != 4 ||
        r.flag_count != 0 || r.word_count != 3 || r.id_count != 0 ||
        r.stack_depth != 3) {
        return 1;
    }

    /* The final tick is 10 + 30 - 1 = 39. At tick 40 the age is exactly
     * the lifetime. Updating the input between calls needs no new handle. */
    uint64_t words[] = {10, 30, 39};
    const ShikakuFacts facts = {.words = words, .word_count = 3};
    for (; words[2] <= 40; ++words[2]) {
        const ShikakuDecision d = shikaku_evaluate(grant, sizeof grant, facts, 4);
        if (d.status != SHIKAKU_OK || d.allowed != (words[2] == 39)) {
            return 1;
        }
        puts(d.allowed == 1 ? "allow" : "deny");
    }
    return 0;
}
