-- corrects: mo-140045
import Mathlib

/-!
https://mathoverflow.net/questions/140045

Problem text shown on lefttosolve.com for mo-140045, word for word:

Is the short argument below a correct proof that inhabitation for simple types is decidable? If not, where does it fail and what is the simplest repair?

**Problem to decide.** In the usual system $TA_\lambda$ of simple types, given a context $\Gamma$ and a type $\tau$, is there a term $X$ with $\Gamma\vdash X:\tau$?

**The argument.** By subject reduction and strong $\beta$-normalisation of typable terms, if $\tau$ has an inhabitant then it has one in $\beta$-normal form. So one can guess a normal solution of $\Gamma\vdash X:\tau$ step by step, nondeterministically:
- (i) if $\Gamma$ contains $x:\sigma_1\to\cdots\to\sigma_n\to\tau$ for some $n\ge0$, select it, set $X\equiv xY_1\cdots Y_n$ and, if $n>0$, consider the parallel problems $\Gamma\vdash Y_1:\sigma_1,\ \dots,\ \Gamma\vdash Y_n:\sigma_n$;
- (ii) if $\tau\equiv\tau_1\to\tau_2$, take a fresh variable $z$, set $X\equiv\lambda z.Y$ and consider $\Gamma,z:\tau_1\vdash Y:\tau_2$.

All types that occur at each step are subtypes of the types in the original problem. The argument concludes that the number of steps is at most polynomial in the size of the input, so that the procedure terminates and decides inhabitation.

**Why it is asked.** The proofs of decidability found in the literature are rather long and use heavier tools (long normal forms, the Curry–Howard isomorphism), which suggests that something may be missing here.

**What counts as an answer**: either a complete proof that the procedure terminates and is correct as described, including a justification of the bound on the number of steps, or the precise gap (for example an input on which the procedure does not stop) together with a short corrected decision procedure and its proof.

The asker proposes to decide inhabitation for the simply typed lambda calculus (variables,
application, abstraction) by guessing a normal inhabitant step by step: either use a
variable x : s1 -> ... -> sn -> t of the context and solve the n goals for s1, ..., sn, or,
for an arrow goal t1 -> t2, add t1 to the context and solve t2. They ask whether anything is
wrong with this reasoning (they also claim the number of steps is polynomial in the size of
the type) and why the published decision procedures are long.

Stated here: (1) the two rules alone do not give an algorithm, since a goal can reappear
forever: in the context [a -> a] the goal a leads by rule (i) to the same goal a, while a is
not inhabited there; (2) the same two rules, cut off at nesting depth m (m + 1), where m is
the number of distinct subtypes of the context and the goal, decide inhabitation exactly:
the Boolean search `solve g t` is true if and only if t is inhabited in context g. The depth
bound counts nested goals only; it is not a bound on running time.

Types are atoms (natural numbers) and arrows; a context is a list of types (variable names
are erased, which changes nothing for inhabitation); `Derives g t` says that some simply
typed term of type t exists in context g, by the variable, application and abstraction rules.

Not stated here: running time. Inhabitation for simple types is PSPACE-complete
(R. Statman, Intuitionistic propositional logic is polynomial-space complete, Theoret.
Comput. Sci. 9 (1979) 67-72), so no polynomial bound on the number of steps is expected.

Earlier work. lukasz's answer 219213 (2015-09-24) gives the looping goal above and points to
the algorithm of C.-B. Ben-Yelles (Type assignment in the lambda-calculus, thesis, Swansea
1979) and, independently, M. Wajsberg (1938), as presented in J. R. Hindley, Basic Simple Type
Theory (1997). In Lean, cslib-community/cslib-frontier (commit f9e0671ae7ef) proves inhabitation
equivalent to Hilbert-style S/K provability (Languages/LambdaCalculus/LocallyNameless/Stlc/
CurryHoward.lean, inhabited_iff_hilbertProvable) and decides full intuitionistic propositional
provability by finite Kripke models (Foundations/Logic/IntuitionisticHeytingGlivenkoKripkeAndModalS4/
Kripke.lean, ipcDecideBool_eq_true_iff). Decidability of inhabitation would follow from these two
together with conservativity of full intuitionistic logic over its implicational fragment, which
is not proved there; neither treats the asker's search. The parent's merged statement
(Aryan-Poonacha, pull requests 74936 and 74942) refutes the polynomial step bound.
Only the Lean statement and its Lean proof are claimed here.
-/

namespace OMA.S_mo_140045_c2

/-- Simple types: atoms and arrows. -/
inductive T where
  | base : Nat → T
  | fn : T → T → T
  deriving DecidableEq

/-- Inhabitation in a context, by the variable, application and abstraction rules. -/
inductive Derives : List T → T → Prop where
  | var {g t} : t ∈ g → Derives g t
  | app {g a b} : Derives g (.fn a b) → Derives g a → Derives g b
  | lam {g a b} : Derives (a :: g) b → Derives g (.fn a b)

/-- All subtypes of a type. -/
def parts : T → Finset T
  | .base i => {.base i}
  | .fn a b => insert (.fn a b) (parts a ∪ parts b)

/-- All subtypes of the context and the goal. -/
def universeOf (g : List T) (t : T) : Finset T :=
  g.foldr (fun x s => parts x ∪ s) (parts t)

/-- The ways to use a variable of type x by rule (i): argument types and result type. -/
def choices : T → List (List T × T)
  | .base i => [([], .base i)]
  | .fn a b => ([], .fn a b) :: (choices b).map fun p => (a :: p.1, p.2)

/-- The two rules, cut off at nesting depth k. -/
def search : Nat → List T → T → Bool
  | 0, _, _ => false
  | k+1, g, t =>
    (match t with
     | .base _ => false
     | .fn a b => search k (a :: g) b) ||
    g.any (fun x => (choices x).any fun p =>
      decide (p.2 = t) && p.1.all (search k g))

/-- The search at depth m (m + 1). -/
def solve (g : List T) (t : T) : Bool :=
  let m := (universeOf g t).card
  search (m * (m+1)) g t

/-- One step of the asker's procedure from goal t in context g, with the goals it leaves. -/
def Step (g : List T) (t : T) (pending : List (List T × T)) : Prop :=
  (∃ x ∈ g, ∃ args, (args,t) ∈ choices x ∧
    pending = args.map (fun a => (g,a))) ∨
  (∃ a b, t = .fn a b ∧ pending = [(a :: g,b)])

theorem main :
    (∀ g t, solve g t = true ↔ Derives g t) ∧
    (let a := T.base 0
     let g := [T.fn a a]
     Step g a [(g,a)] ∧ ¬ Derives g a) := by
  sorry

end OMA.S_mo_140045_c2
