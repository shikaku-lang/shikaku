/-!
# What can we recover from the information we kept?

If two inputs leave the same registers, every deterministic suffix
that reads only those registers gives the same answer. If two inputs
have the same public part, an allowed trace must likewise agree.
In both cases the question is whether one observation determines
another. The two applications put different limits on the information
that may be lost.

See Hunt, Sands, and Stucki, *Reconciling Shannon and Scott with a
Lattice of Computable Information*, section 2.1, Proposition 1.
-/

set_option autoImplicit false
namespace Superoptimize

variable {α β γ δ : Type}

/-- Take α to be the admitted inputs. A conflicting pair suffices to
refute the dependency, even if the pair came from a small sample. -/
def Determines (view : α → β) (result : α → γ) : Prop :=
  ∀ a b, view a = view b → result a = result b

/-- We may choose any answer on unreachable states. The nonempty
codomain supplies a default there, even for an empty input domain.
The resulting function need not be computable in a given language. -/
theorem determines_iff [Nonempty γ] (view : α → β) (result : α → γ) :
    Determines view result ↔ ∃ h : β → γ, ∀ a, h (view a) = result a := by
  constructor
  · intro same
    classical
    -- Choose one input per reachable state. Every representative of
    -- that state needs the same answer, so the choice cannot matter.
    refine ⟨fun s => if h : ∃ a, view a = s then result h.choose else Classical.ofNonempty, ?_⟩
    intro a
    have hit : ∃ b, view b = view a := ⟨a, rfl⟩
    dsimp only
    rw [dite_eq_left hit]
    exact same _ _ hit.choose_spec
  · rintro ⟨h, correct⟩ a b eq
    exact (correct a).symm.trans ((congrArg h eq).trans (correct b))

/-- Read backwards for pruning. If two rows already conflict, no
further deterministic computation on the state can separate them. -/
theorem Determines.before {view : α → β} {result : α → γ} (step : β → δ)
    (after : Determines (step ∘ view) result) : Determines view result :=
  fun a b eq => after a b (congrArg step eq)

/-- A failed sample refutes the full dependency. Passing a sample
alone says nothing about pairs outside it. -/
theorem Determines.sample {view : α → β} {result : α → γ}
    (full : Determines view result) (inputs : δ → α) :
    Determines (view ∘ inputs) (result ∘ inputs) :=
  fun a b => full (inputs a) (inputs b)

end Superoptimize
