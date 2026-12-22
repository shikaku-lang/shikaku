<img src="art/shikaku.svg" align="right" width="88" alt="A vermilion brushstroke square">

# Shikaku

An experimental language for authorization predicates, starting with a Lean specification.

[The first proof](Shikaku.lean) shows that checking a grant's age accepts
exactly the intended time interval. A grant starting at tick 10 for 30 ticks
is valid at 10 and 39, but expires at 40.

With [Elan](https://lean-lang.org/install/) installed, check the proof:

```sh
lake build
```
