# Shikaku v1

This document specifies the text accepted by the reference compiler and
the bytes accepted by the interpreter. The language is a quantifier-free,
many-sorted fragment of first-order logic. Its only free variables are
the indexed facts. The sort names below are not declarations.

## Text

A source is at most 65,536 bytes of UTF-8, including comments. ASCII space,
tab, CR, and LF separate tokens. A semicolon starts a comment through the
next CR, LF, or end of file. Parentheses are separate tokens even without
spaces. Read all other tokens maximally. Names are case-sensitive.

In this EBNF, quoted strings denote tokens except that the colon and
decimal digits in a slot or literal must form one token. Square brackets
denote optional text. Exactly one Boolean expression must consume the file.

```ebnf
policy  = flag, EOF ;
flag    = "true" | "false" | "flag:", byte
        | "(", "not", flag, ")"
        | "(", ("and" | "or"), flag, flag, ")"
        | "(", ("eq.word" | "lt" | "le"), word, word, ")"
        | "(", "eq.id", id, id, ")"
        | "(", "within", word, word, word, ")" ;
word    = "word:", byte | "const:", byte ;
id      = "id:", byte ;
byte    = "0" | nonzero, [ digit, [ digit ] ] ;
digit   = "0" | nonzero ;
nonzero = "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" ;
```

A `byte` must also have numeric value at most 255. For example, `flag:0`
is valid. `flag:00`, `flag: 0`, `word:-1`, and `const:256` are errors.
A slot index starts at zero within its own table. A constant is a literal,
not a slot. There are no implicit conversions.

## Inputs and evaluation

| Sort | Rust value | Permitted operations |
| --- | --- | --- |
| `flag` | `bool` | Logical negation, conjunction, and disjunction |
| `word` | `u64` | Unsigned equality, ordering, and window membership |
| `id` | `[u8; 16]` | Equality of all 16 bytes |

Evaluate arguments from left to right, including both sides of `and` and
`or`. A missing fact stops evaluation even if the other operand determines
the result. Inputs are borrowed for one evaluation. No instruction can
read a clock, follow a pointer in input data, or call a host function.

`(within start width now)` tests `start <= now < start + width` using
mathematical addition. A zero width is always false. To implement this
without overflow, first reject `now < start`, then test
`now - start < width`. No time unit is implicit.

## Bytecode

The four bytes `53 48 4b 01` (hex) identify SHK version 1. Each instruction
is exactly two bytes: opcode, then operand. There are no variable-length
fields, padding, terminators, or trailing data. The following opcode column
is **decimal**. In a stack effect, the rightmost input is on top. Lower
values are preserved. Every instruction pushes exactly one value.

| Opcode | Operand | Source | Stack inputs | Result |
| ---: | --- | --- | --- | --- |
| 0 | 0 or 1 | `false`, `true` | none | Boolean literal |
| 1 | i | `flag:i` | none | flags[i] |
| 2 | i | `word:i` | none | words[i] |
| 3 | i | `id:i` | none | ids[i] |
| 4 | n | `const:n` | none | n widened to a word |
| 5 | 0 | `not` | flag | Negation |
| 6 | 0 | `and` | flag, flag | Conjunction |
| 7 | 0 | `or` | flag, flag | Disjunction |
| 8 | 0 | `eq.word` | word, word | Equality |
| 9 | 0 | `eq.id` | id, id | Equality |
| 10 | 0 | `lt` | word a, word b | a < b |
| 11 | 0 | `le` | word a, word b | a <= b |
| 12 | 0 | `within` | word start, word width, word now | Window membership |

For example, `(lt word:0 word:1)` encodes as
`53 48 4b 01 02 00 02 01 0a 00` in hex. For inputs 12 and 20 it returns
true. Reversing the loads changes the comparison.

## Validation and budget

Start with an empty stack. Reject any bad header, partial instruction,
unknown opcode, unexpected operand, stack underflow, type mismatch, or
stack deeper than 32 values. The only valid final stack contains one
Boolean. There must be 1 to 1,024 instructions, so the longest program
is 2,052 bytes including the header. Each source atom and operator
contributes one instruction.

The Rust API exposes the required table lengths and peak operand depth
through `Program::requirements()`. A program that loads only `word:255`
still needs 256 word slots. The flag and ID tables can be empty in that
case. A required slot that is absent is an evaluation error.

A validated program of N instructions requires a budget of at least N.
The header and validation pass are outside that budget. With too small
a budget, reject the call before reading any inputs. There are no jumps,
partial results, resumptions, or refunds. Execution errors are distinct
from `false` in the API. Neither authorizes a request.
