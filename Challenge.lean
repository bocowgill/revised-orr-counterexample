module

public import Mathlib

/-!
# Counterexample to Rosenberg's revised Orr conjecture

A family of random binary fitness landscapes with identically distributed fitnesses,
positive adjacent-fitness correlation, a vanishing fraction of strict local maxima,
and mean gradient-adaptive-walk length tending to one.

We use a binary parity-check code, which is independent and dominating in the hypercube.
Every codeword is a strict local optimum and every other genotype has a codeword neighbor
with higher fitness than any noncodeword. Random translation gives identical marginal
fitness laws. A common independent offset yields positive ensemble correlation at every
length. A first-bit background also gives positive spatial correlation within every realized
landscape at sufficiently large lengths.

The index `n` denotes a genome of length `n+1`, so all positive lengths are represented.
The main theorem is `RevisedOrr.counterexample`; `RevisedOrr.revised_orr_false` states the
negation of the conjecture restricted to binary finite random fields and gradient walks.

Source: Noah A. Rosenberg, *A sharp minimum on the mean number of steps taken in adaptive walks*,
J. Theoret. Biol. 237 (2005), 17–22, §5.
<https://web.stanford.edu/group/rosenberglab/papers/adaptive.pdf>
-/

open scoped BigOperators Topology
open Filter

@[expose] public section

namespace RevisedOrr

noncomputable section

/-- Binary sequences of positive length `n + 1`. -/
abbrev Genome (n : ℕ) := Fin (n + 1) → ZMod 2

/-- The binary vector with a one in exactly coordinate `i`. -/
def basisBit {n : ℕ} (i : Fin (n+1)) : Genome n := Pi.single i (1 : ZMod 2)

/-- Change the bit of a genome at coordinate `i`. -/
def flip {n : ℕ} (x : Genome n) (i : Fin (n+1)) : Genome n := x+basisBit i

/-- One-mutation adjacency. -/
def Adj {n : ℕ} (x y : Genome n) : Prop := ∃ i, y=flip x i

/-- Independent uniform translation and uniform two-point offset. -/
abbrev Seed (n : ℕ) := Genome n × Fin 2

/-- Strict local optimum in the sense of Rosenberg's Section 2. -/
def LocalOptimum {n : ℕ} (f : Genome n→ℝ) (x : Genome n) : Prop :=
  ∀ y, Adj x y → f y<f x

/-- An adaptive walk using the maximum-fitness adjacent genome at every step. It stops at
its first local optimum. The steps in this example all strictly increase fitness. -/
inductive GreedyWalk {n : ℕ} (f : Genome n→ℝ) : Genome n → ℕ → Prop
  | stop {x} (opt : LocalOptimum f x) : GreedyWalk f x 0
  | step {x y l} (nonopt : ¬LocalOptimum f x) (adj : Adj x y)
      (best : ∀ z, Adj x z → f z≤f y) (increase : f x<f y)
      (tail : GreedyWalk f y l) : GreedyWalk f x (l+1)

open scoped Classical in
/-- The fraction of genomes that are strict local optima. -/
def optimumFraction {n : ℕ} (f : Genome n→ℝ) : ℝ :=
  𝔼 x, if LocalOptimum f x then 1 else 0

/-- Covariance with respect to the uniform law on a finite sample space. -/
def covariance {α : Type*} [Fintype α] (f g : α→ℝ) : ℝ :=
  (𝔼 i, f i*g i)-(𝔼 i, f i)*(𝔼 i, g i)

/-- Pearson's correlation coefficient. Positive variances are required when using it. -/
def pearson {α : Type*} [Fintype α] (f g : α→ℝ) : ℝ :=
  covariance f g / Real.sqrt (covariance f f*covariance g g)

/-- The two variables have nonzero variances and positive correlation. -/
def PositivelyCorrelated {α : Type*} [Fintype α] (f g : α→ℝ) : Prop :=
  0<covariance f f ∧ 0<covariance g g ∧ 0<pearson f g

/-- A uniformly chosen ordered adjacent pair: choose a uniform genome and independently
choose a uniform coordinate to flip. Each ordered one-mutation edge is represented once. -/
abbrev Edge (n : ℕ) := Genome n × Fin (n+1)

/-- Independent uniform translation, ordered edge, and common offset. -/
abbrev Sample (n : ℕ) := (Genome n × Edge n) × Fin 2

/-- Fitness at the first endpoint of a random oriented edge in a random landscape. -/
def firstFitness {n : ℕ} (F : Seed n→Genome n→ℝ) (p : Sample n) : ℝ :=
  F (p.1.1,p.2) p.1.2.1

/-- Fitness at the second endpoint, in the same random landscape. -/
def secondFitness {n : ℕ} (F : Seed n→Genome n→ℝ) (p : Sample n) : ℝ :=
  F (p.1.1,p.2) (flip p.1.2.1 p.1.2.2)

abbrev FitnessFamily := (n : ℕ) → Seed n → Genome n → ℝ
abbrev LengthFamily := (n : ℕ) → Seed n → Genome n → ℕ

def meanOptimumFraction (F : FitnessFamily) (n : ℕ) : ℝ :=
  𝔼 ω, optimumFraction (F n ω)

def meanLength (L : LengthFamily) (n : ℕ) : ℝ := 𝔼 ω, 𝔼 x, (L n ω x:ℝ)

/-- Rosenberg's three hypotheses, together with the nonnegative fitness and absence of
neighboring ties required in the paper's definition of a fitness landscape. This models
the finite uniformly sampled random-field special case. The correlation coefficient
is taken over an independent uniform landscape seed and ordered one-mutation edge. -/
structure SatisfiesRosenbergHypotheses (F : FitnessFamily) : Prop where
  nonnegative : ∀ n ω x, 0≤F n ω x
  no_adjacent_ties : ∀ n ω x y, Adj x y → F n ω x≠F n ω y
  optima_vanish : Tendsto (meanOptimumFraction F) atTop (𝓝 0)
  identical_marginals : ∀ n x y (test : ℝ→ℝ),
    (𝔼 ω, test (F n ω x))=𝔼 ω, test (F n ω y)
  nonnegative_adjacent_correlation : ∀ n,
    let X := firstFitness (F n)
    let Y := secondFitness (F n)
    0<covariance X X ∧ 0<covariance Y Y ∧ 0≤pearson X Y

/-- The proposed asymptotic lower bound, restricted to binary finite random fields and
gradient adaptive algorithms. Rosenberg's conjecture implies this claim for the particular
finite sample spaces chosen here. The result below refutes even this restricted claim. -/
def RevisedOrrFiniteGradientClaim : Prop :=
  ∀ (F : FitnessFamily) (L : LengthFamily),
    SatisfiesRosenbergHypotheses F →
    (∀ n ω x, GreedyWalk (F n ω) x (L n ω x)) →
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, Real.exp 1-1-ε ≤ meanLength L n

/-- Complete counterexample to the revised Orr lower bound. The fitness hypotheses hold,
the adaptive walks are greedy, and the expected length tends to one. Ensemble adjacent-fitness
correlation is strictly positive at every positive genome length, and within-landscape
correlation is positive for every realization at sufficiently large lengths. The proposed
bound fails by a fixed positive gap at every positive length. -/
theorem counterexample : ∃ (F : FitnessFamily) (L : LengthFamily),
    SatisfiesRosenbergHypotheses F ∧
    (∀ n ω x, GreedyWalk (F n ω) x (L n ω x)) ∧
    (∀ n, PositivelyCorrelated (firstFitness (F n)) (secondFitness (F n))) ∧
    (∀ n≥100, ∀ ω,
      PositivelyCorrelated (fun p : Edge n ↦ F n ω p.1) (fun p : Edge n ↦ F n ω (flip p.1 p.2))) ∧
    Tendsto (meanLength L) atTop (𝓝 1) ∧
    ∃ ε>0, ∀ n, meanLength L n<Real.exp 1-1-ε := by sorry

/-- Rosenberg's revised Orr conjecture fails even for the binary finite gradient case. -/
theorem revised_orr_false : ¬RevisedOrrFiniteGradientClaim := by sorry

end
end RevisedOrr
