#ifndef SHIKAKU_H
#define SHIKAKU_H

/* Generated with cbindgen 0.29.4. Do not edit; see FFI.md. */

#include <stddef.h>
#include <stdint.h>

/**
 * C interface version, independent of the bytecode format.
 */
#define SHIKAKU_ABI_VERSION 1

/**
 * The operation completed. For evaluation, also check allowed.
 */
#define SHIKAKU_OK 0

/**
 * A required pointer is null or misaligned, or a table exceeds 256 entries.
 */
#define SHIKAKU_INVALID_ARGUMENT 1

/**
 * An input flag is neither 0 nor 1.
 */
#define SHIKAKU_INVALID_FLAG 2

/**
 * Missing or unrecognized program header.
 */
#define SHIKAKU_INVALID_HEADER 3

/**
 * More than 10,244 bytes including the header, or more than 1,024 instructions.
 */
#define SHIKAKU_TOO_LONG 4

/**
 * The last instruction lacks an operand or literal bytes.
 */
#define SHIKAKU_TRUNCATED_INSTRUCTION 5

/**
 * Unknown opcode.
 */
#define SHIKAKU_UNKNOWN_OPCODE 6

/**
 * Noncanonical instruction operand.
 */
#define SHIKAKU_INVALID_OPERAND 7

/**
 * More than 32 live values.
 */
#define SHIKAKU_STACK_OVERFLOW 8

/**
 * Too few operands.
 */
#define SHIKAKU_STACK_UNDERFLOW 9

/**
 * Wrong operand or result type.
 */
#define SHIKAKU_TYPE_MISMATCH 10

/**
 * The final stack does not have exactly one value.
 */
#define SHIKAKU_INVALID_RESULT 11

/**
 * Insufficient instruction budget.
 */
#define SHIKAKU_BUDGET_EXCEEDED 12

/**
 * A required input is missing.
 */
#define SHIKAKU_MISSING_INPUT 13

/**
 * Validation result. All counts are zero on error.
 */
typedef struct ShikakuRequirements {
  /**
   * SHIKAKU_OK or an error code.
   */
  uint32_t status;
  /**
   * Minimum successful instruction budget.
   */
  size_t instruction_count;
  /**
   * Minimum number of flags.
   */
  size_t flag_count;
  /**
   * Minimum number of words.
   */
  size_t word_count;
  /**
   * Minimum number of 16-byte IDs.
   */
  size_t id_count;
  /**
   * Peak stack depth in values.
   */
  size_t stack_depth;
} ShikakuRequirements;

/**
 * Authorize only when status == SHIKAKU_OK and allowed == 1.
 * Returning a struct prevents using a nonzero error as a true result.
 */
typedef struct ShikakuDecision {
  /**
   * SHIKAKU_OK for either policy answer, or an error code.
   */
  uint32_t status;
  /**
   * Exactly 1 for allow. Always 0 on denial or error.
   */
  uint8_t allowed;
} ShikakuDecision;

/**
 * Borrowed inputs. Counts are in elements, not bytes. A zero count
 * permits a null pointer. Each table holds at most 256 entries.
 */
typedef struct ShikakuFacts {
  /**
   * One byte per flag, exactly 0 or 1.
   */
  const uint8_t *flags;
  /**
   * Number of flags.
   */
  size_t flag_count;
  /**
   * Naturally aligned, native-endian words.
   */
  const uint64_t *words;
  /**
   * Number of words.
   */
  size_t word_count;
  /**
   * Contiguous 16-byte IDs in slot order, with no padding.
   */
  const uint8_t *ids;
  /**
   * Number of IDs, NOT the length of the byte array.
   */
  size_t id_count;
} ShikakuFacts;

#ifdef __cplusplus
extern "C" {
#endif // __cplusplus

/**
 * Compare with SHIKAKU_ABI_VERSION before using the other functions.
 */
uint32_t shikaku_abi_version(void);

/**
 * Validate the complete program without reading any facts. No pointer
 * is retained. Pass the length in bytes.
 *
 * # Safety
 * Nonempty, nonnull input must name initialized bytes in one live
 * allocation, readable and unchanged until this function returns.
 */
struct ShikakuRequirements shikaku_validate(const uint8_t *code, size_t len);

/**
 * Validate len bytes and evaluate once. No pointers are retained.
 * Validation and the instruction budget check precede reading facts.
 *
 * # Safety
 * Initialize every pointer and count. Each nonempty, nonnull buffer
 * must contain the specified number of initialized elements in one
 * live allocation, readable and unchanged for the call. Supply 16
 * bytes per ID. Misaligned word pointers are rejected before use.
 */
struct ShikakuDecision shikaku_evaluate(const uint8_t *code,
                                        size_t len,
                                        struct ShikakuFacts facts,
                                        size_t budget);

#ifdef __cplusplus
}  // extern "C"
#endif  // __cplusplus

#endif  /* SHIKAKU_H */
