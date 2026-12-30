import OMAStatements.S_minimal_k_degree

/-!
# Minimal K-degree: the machine is a formality, the degree is the question

The statement asks for an optimal prefix-free machine `U` together with a sequence
`x` above the bottom whose lower cone, under `≤_K` computed with `U`, contains only
the bottom degree and `x`'s own degree.  Two quite different ingredients are
involved.

* `H1` — **an optimal prefix-free machine exists.**  This is the standard
  universal-machine construction (Levin, Chaitin): enumerate prefix machines,
  simulate the `e`-th on input `0^e 1 p`, and the coding overhead is the constant
  `e + 1`.  It is a formalisation target for Mathlib's `Partrec` and `Part`, not an
  open problem.  The statement's `Optimal` also asks that every word has some
  description, which the identity-with-length-prefix machine supplies.
* `H2` — **for every optimal `U` there is a minimal non-trivial `x`.**  This is the
  open question.  Stating it for *all* optimal machines costs nothing: two optimal
  machines simulate each other with constant overhead, so `≤_K` and the bottom
  degree do not depend on the choice (the statement's own comment says so).  The
  universal form keeps `H2` independent of whichever machine `H1` happens to build.

The glue instantiates `H2` at the machine given by `H1`.  Neither hypothesis is
enough alone.  `H2` is vacuous without some optimal machine to apply it to, and
`H1` says nothing about degrees.

Context for `H2`.  The bottom degree is the class of `K`-trivial sequences, which
by Solovay contains non-computable members, and by Nies coincides with
low-for-`K`.  For plain complexity `C` the analogous structure has no maximal
degree (Merkle–Stephan).  A minimal `x` would need every `y` with
`K(y↾n) ≤ K(x↾n) + O(1)` to be either `K`-trivial or of the same degree.  The
known constructions of `K`-degrees, such as joins and splittings via
Kraft–Chaitin, tend to produce intermediate degrees below any non-trivial one.
That is why the existence question is open in both directions.

Source: Miller and Nies, *Randomness and computability: open questions* (2006).
-/

namespace OMA.R_minimal_k_degree_R1

open OMA.S_minimal_k_degree

/-- **An optimal prefix-free machine exists.** -/
def H1 : Prop := ∃ U : Decoder, Optimal U

/-- **Every optimal machine has a minimal non-trivial degree.** -/
def H2 : Prop :=
  ∀ U : Decoder, Optimal U → ∃ x : ℕ → Bool,
    ¬ LeK U x (fun _ => false) ∧
      ∀ y, LeK U y x → LeK U y (fun _ => false) ∨ LeK U x y

theorem main : H1 → H2 → type_of% @OMA.S_minimal_k_degree.main := by
  intro h1 h2
  obtain ⟨U, hU⟩ := h1
  exact ⟨U, hU, h2 U hU⟩

end OMA.R_minimal_k_degree_R1
