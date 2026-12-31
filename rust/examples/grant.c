/*
 * # Calling a Shikaku policy from C
 *
 * Imagine a file server written in C. It can grant a reader temporary
 * access to a file. Each time the reader asks for another block, the
 * server has to decide whether the grant is still in effect.
 *
 * ## About
 *
 * The server keeps time in ticks, the steps of a clock that never runs
 * backward. Shikaku checks the time rule using numbers supplied by the
 * server. The same compiled rule can serve every reader because each
 * call supplies its own start tick, lifetime, and current tick.
 *
 * The rule is a small array of bytes. A second array holds the numbers
 * for one request. C lends both arrays to a library written in Rust.
 * The header tells C how to pass those arrays and interpret the result.
 * Those calling conventions form the application binary interface (ABI).
 *
 * Two questions come back across that boundary. Did the library have
 * enough information to run the rule? If it did, is the grant still
 * valid at the supplied tick?
 *
 * ## Example
 *
 * A grant starts at tick 10 and lasts for 30 ticks. Is tick 40 included?
 *
 * Call the Rust virtual machine (VM) twice from C, changing only the clock.
 * The host supplies all the data, including the clock. The policy answers
 * just the time question. The host still decides which grant to trust and
 * what to do with the answer.
 *
 * From rust/ on Linux, build and link the static library with these commands.
 * See FFI.md for the shared library and the complete buffer contract.
 *
 *   cargo rustc --locked --lib --release --features ffi,std --crate-type staticlib
 *   cc -std=c11 -I include examples/grant.c target/release/libshikaku.a -ldl -lpthread -lm -lrt -lutil -o target/grant-c
 *   ./target/grant-c
 *
 * Expect "allow" followed by "deny". Returning 0 from main means both
 * answers matched the example, including the denial.
 */
#include "shikaku.h"
#include <stdio.h>

int main(void) {
    /*
     * First check that this header and the linked library agree on how
     * to call one another. The C ABI version is independent of the format
     * marker inside the program. Validation checks the latter below.
     */
    if (shikaku_abi_version() != SHIKAKU_ABI_VERSION) {
        return 1;
    }

    /*
     * These are the bytes compiled from ../../examples/grant.shk. They
     * also appear as Grant.program in ../../lean/Shikaku/Grant.lean.
     * The header is ASCII SHK and marker 1 for the scalar VM. Read the
     * remaining bytes in pairs. Opcode 2 loads the word at the following
     * index. The final pair, 12 and its reserved zero, applies "within".
     */
    static const uint8_t grant[] = {'S', 'H', 'K', 1, 2, 0, 2, 1, 2, 2, 12, 0};

    /*
     * Validate before supplying any facts. The three loads place start,
     * lifetime, and now on the stack. "within" consumes all three and
     * leaves one Boolean. Hence four instructions, a peak of three live
     * values, and three required words. No flags or IDs are read.
     *
     * sizeof grant counts bytes because grant is an array of uint8_t in
     * this scope. A function receiving a pointer needs a separate length.
     */
    const ShikakuRequirements r = shikaku_validate(grant, sizeof grant);
    if (r.status != SHIKAKU_OK || r.instruction_count != 4 ||
        r.flag_count != 0 || r.word_count != 3 || r.id_count != 0 ||
        r.stack_depth != 3) {
        return 1;
    }

    /*
     * word_count counts native uint64_t elements. The designated initializer
     * leaves the unused tables with null pointers and zero counts. Passing
     * this descriptor by value copies the pointer, so both calls read the
     * same array. Rust retains no pointers after a call returns.
     *
     * Keep every supplied buffer initialized, aligned, readable, and
     * unchanged in one live allocation throughout each call. The host
     * must ensure that the counts fit the actual storage.
     */
    uint64_t words[] = {10, 30, 39};
    const ShikakuFacts facts = {.words = words, .word_count = 3};

    /*
     * The grant covers [start, start + lifetime). First rule out an
     * earlier tick. Then subtract start from both sides of the upper
     * bound to get now - start < lifetime. This lets the VM avoid a sum
     * that might overflow uint64_t. At tick 39 the age is 29 and at 40
     * it is 30. Only the first age is strictly below the lifetime.
     */
    for (; words[2] <= 40; ++words[2]) {
        /*
         * The C wrapper in ../src/ffi.rs revalidates the bytes on every
         * call. The budget of four pays for the four policy instructions.
         * A budget of three would fail before reading any facts.
         */
        const ShikakuDecision d = shikaku_evaluate(grant, sizeof grant, facts, 4);

        /*
         * SHIKAKU_OK means the VM reached an answer. Only allowed == 1
         * grants permission on success. Both a denial and an error set
         * allowed to 0, so check status first or an error at tick 40
         * could look like the expected denial.
         */
        if (d.status != SHIKAKU_OK || d.allowed != (words[2] == 39)) {
            return 1;
        }
        puts(d.allowed == 1 ? "allow" : "deny");
    }
    return 0;
}
