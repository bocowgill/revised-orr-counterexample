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

public section

namespace RevisedOrr

noncomputable section

/-- Binary sequences of positive length `n + 1`. -/
abbrev Genome (n : ℕ) := Fin (n + 1) → ZMod 2

def k (n : ℕ) : ℕ := Nat.log 2 (n + 2)
abbrev Syndrome (n : ℕ) := Fin (k n) → ZMod 2
abbrev NonzeroSyndrome (n : ℕ) := {v : Syndrome n // v ≠ 0}

private theorem k_pos (n : ℕ) : 0 < k n := Nat.log_pos (by decide) (by omega)

private theorem syndrome_card (n : ℕ) : Fintype.card (Syndrome n) = 2 ^ k n := by
  simp [ZMod.card]

instance nonzeroSyndrome_nonempty (n : ℕ) : Nonempty (NonzeroSyndrome n) := by
  refine ⟨⟨fun _ ↦ 1, ?_⟩⟩
  intro h
  have he := congrFun h ⟨0,k_pos n⟩
  norm_num at he

private theorem column_card_le (n : ℕ) :
    Fintype.card (NonzeroSyndrome n) ≤ n+1 := by
  rw [Fintype.card_subtype_compl (fun v : Syndrome n ↦ v=0), syndrome_card,
    Fintype.card_subtype_eq]
  have h := Nat.pow_log_le_self 2 (show n+2≠0 by omega)
  change 2^k n≤n+2 at h
  omega

private def columnEmbedding (n : ℕ) : NonzeroSyndrome n ↪ Fin (n+1) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using column_card_le n))

/-- The parity-check columns list all nonzero syndromes, with repetitions where necessary. -/
def column (n : ℕ) : Fin (n+1) → NonzeroSyndrome n := Function.invFun (columnEmbedding n)

private theorem column_surj (n : ℕ) : Function.Surjective (column n) :=
  Function.invFun_surjective (columnEmbedding n).injective

/-- The binary vector with a one in exactly coordinate `i`. -/
@[expose] def basisBit {n : ℕ} (i : Fin (n+1)) : Genome n := Pi.single i (1 : ZMod 2)

/-- Change the bit of a genome at coordinate `i`. -/
@[expose] def flip {n : ℕ} (x : Genome n) (i : Fin (n+1)) : Genome n := x+basisBit i

/-- One-mutation adjacency. -/
@[expose] def Adj {n : ℕ} (x y : Genome n) : Prop := ∃ i, y=flip x i

private theorem bit_cases (z : ZMod 2) : z=0 ∨ z=1 := by
  have h := ZMod.val_lt z
  have h' : z.val=0 ∨ z.val=1 := by omega
  rcases h' with h0|h1
  · exact Or.inl ((ZMod.val_eq_zero z).mp h0)
  · right
    apply ZMod.val_injective 2
    simpa [ZMod.val_one'' (by decide : (2:ℕ)≠1)] using h1

private theorem bit_add_self (z : ZMod 2) : z+z=0 := by
  rcases bit_cases z with rfl|rfl <;> decide

private theorem genome_add_self {n : ℕ} (x : Genome n) : x+x=0 := by
  ext i
  exact bit_add_self (x i)

private theorem flip_involutive {n : ℕ} (x : Genome n) (i : Fin (n+1)) :
    flip (flip x i) i=x := by
  unfold flip
  rw [add_assoc,genome_add_self,add_zero]

private theorem flip_ne_self {n : ℕ} (x : Genome n) (i : Fin (n+1)) : flip x i≠x := by
  intro h
  have he := congrFun h i
  change x i+(basisBit i) i=x i at he
  simp [basisBit] at he

private theorem flip_injective {n : ℕ} (x : Genome n) : Function.Injective (flip x) := by
  intro i j h
  by_contra hij
  have he := congrFun h i
  simp [flip,basisBit,Pi.single_eq_of_ne hij] at he

/-- The one-coordinate formulation of adjacency agrees with flipping a binary bit. -/
theorem adj_iff {n : ℕ} {x y : Genome n} :
    Adj x y ↔ ∃ i, x i≠y i ∧ ∀ j≠i, x j=y j := by
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨i, ?_, ?_⟩
    · simp [flip,basisBit]
    · intro j hj
      simp [flip,basisBit,Pi.single_eq_of_ne hj]
  · rintro ⟨i,hi,hrest⟩
    refine ⟨i,?_⟩
    funext j
    by_cases hj : j=i
    · subst j
      change y i=x i+(basisBit i) i
      rw [show basisBit i i=1 by simp [basisBit]]
      rcases bit_cases (x i) with hx|hx <;> rcases bit_cases (y i) with hy|hy <;>
        simp_all; decide
    · simp [flip,basisBit,Pi.single_eq_of_ne hj,hrest j hj]

/-- One-mutation adjacency is symmetric. -/
theorem adj_symm {n : ℕ} {x y : Genome n} (h : Adj x y) : Adj y x := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,(flip_involutive x i).symm⟩

/-- One-mutation adjacency has no self-edges. -/
theorem adj_irrefl {n : ℕ} (x : Genome n) : ¬Adj x x := by
  rintro ⟨i,h⟩
  exact flip_ne_self x i h.symm

private theorem reach_add_bits {n : ℕ} (x : Genome n) (s : Finset (Fin (n+1))) :
    Relation.ReflTransGen Adj x (x+∑ i∈s,basisBit i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen Adj x x)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h := Relation.ReflTransGen.tail ih
      (show Adj (x+∑ j∈s,basisBit j) (flip (x+∑ j∈s,basisBit j) i) from ⟨i,rfl⟩)
    convert h using 1
    unfold flip
    abel

/-- The binary one-mutation graph is connected: flip all coordinates on which the
starting and target genomes differ. -/
theorem adj_connected {n : ℕ} (x y : Genome n) : Relation.ReflTransGen Adj x y := by
  let s := Finset.univ.filter (fun i : Fin (n+1) ↦ x i≠y i)
  have h := reach_add_bits x s
  have he : x+∑ i∈s,basisBit i=y := by
    funext j
    change x j+(∑ i∈s,basisBit i) j=y j
    rw [Finset.sum_apply]
    have hsum : (∑ i∈s,basisBit i j)=∑ i∈s, (if j=i then (1:ZMod 2) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hij : j=i
      · subst i
        simp [basisBit]
      · simp [hij,basisBit]
    rw [hsum,Finset.sum_ite_eq]
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases bit_cases (x j) with hx|hx <;> rcases bit_cases (y j) with hy|hy <;>
      simp [hx,hy,show (1:ZMod 2)+1=0 by decide]
  simpa only [he] using h

/-- The parity-check map of the binary code. -/
def syn (n : ℕ) : Genome n →+ Syndrome n where
  toFun x := ∑ i, x i • (column n i).val
  map_zero' := by simp
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]

private theorem syn_basisBit {n : ℕ} (i : Fin (n+1)) :
    syn n (basisBit i)=(column n i).val := by
  classical
  change (∑ j : Fin (n+1), basisBit i j • (column n j).val) = _
  rw [Finset.sum_eq_single i]
  · simp [basisBit]
  · intro j _ hj
    simp [basisBit,Pi.single_eq_of_ne hj]
  · simp

private theorem syn_flip {n : ℕ} (x : Genome n) (i : Fin (n+1)) :
    syn n (flip x i)=syn n x+(column n i).val := by
  rw [flip,map_add,syn_basisBit]

private theorem syn_surjective (n : ℕ) : Function.Surjective (syn n) := by
  intro y
  by_cases hy : y=0
  · exact ⟨0,by simp [hy]⟩
  · obtain ⟨i,hi⟩ := column_surj n ⟨y,hy⟩
    exact ⟨basisBit i, by rw [syn_basisBit,hi]⟩

/-- The independent, dominating code of zero-syndrome genomes. -/
def InCode (n : ℕ) (x : Genome n) : Prop := syn n x=0

instance (n : ℕ) : DecidablePred (InCode n) := fun x ↦ inferInstanceAs (Decidable (syn n x=0))

private theorem code_independent {n : ℕ} {x y : Genome n}
    (hx : InCode n x) (hxy : Adj x y) : ¬InCode n y := by
  rintro hy
  obtain ⟨i,rfl⟩ := hxy
  change syn n x=0 at hx
  change syn n (flip x i)=0 at hy
  rw [syn_flip,hx,zero_add] at hy
  exact (column n i).property hy

private theorem code_dominates {n : ℕ} {x : Genome n} (hx : ¬InCode n x) :
    ∃ y, Adj x y ∧ InCode n y := by
  change syn n x≠0 at hx
  obtain ⟨i,hi⟩ := column_surj n ⟨syn n x,hx⟩
  refine ⟨flip x i,⟨i,rfl⟩,?_⟩
  change syn n (flip x i)=0
  rw [syn_flip,hi]
  ext j
  exact bit_add_self (syn n x j)


private theorem expect_prod {α β : Type*} [Fintype α] [Fintype β] (f : α×β→ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← Finset.univ_product_univ,Finset.expect_product]

private theorem expect_add_right {α : Type*} [Fintype α] [AddGroup α]
    (f : α→ℝ) (a : α) : (𝔼 x, f (x+a)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight a) _ _ fun _↦rfl

private theorem expect_nonneg {α : Type*} [Fintype α] (f : α→ℝ)
    (h : ∀ x, 0≤f x) : 0≤𝔼 x, f x :=
  Finset.expect_nonneg fun x _↦h x

private theorem expect_mono {α : Type*} [Fintype α] {f g : α→ℝ}
    (h : ∀ x, f x≤g x) : (𝔼 x, f x)≤𝔼 x, g x :=
  Finset.expect_le_expect fun x _↦h x

private theorem expect_le_const {α : Type*} [Fintype α] [Nonempty α] {f : α→ℝ}
    {c : ℝ} (h : ∀ x, f x≤c) : (𝔼 x, f x)≤c :=
  (expect_mono h).trans_eq (Fintype.expect_const c)

instance code_nonempty (n : ℕ) : Nonempty {x : Genome n // InCode n x} :=
  ⟨⟨0,by simp [InCode]⟩⟩

private def synSection (n : ℕ) : Syndrome n→Genome n := Function.surjInv (syn_surjective n)

private theorem synSection_spec (n : ℕ) (y : Syndrome n) : syn n (synSection n y)=y :=
  Function.rightInverse_surjInv (syn_surjective n) y

/-- All parity-check fibers have the same cardinality, witnessed by translation. -/
private def codeEquiv (n : ℕ) : Genome n ≃ Syndrome n × {x : Genome n // InCode n x} where
  toFun x := ⟨syn n x,⟨x-synSection n (syn n x),by simp [InCode,synSection_spec]⟩⟩
  invFun p := synSection n p.1+p.2.val
  left_inv x := by
    change synSection n (syn n x)+(x-synSection n (syn n x))=x
    abel
  right_inv p := by
    obtain ⟨y,z⟩ := p
    have hz : syn n z.val=0 := z.property
    have h : syn n (synSection n y+z.val)=y := by simp [synSection_spec,hz]
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change synSection n y+z.val-synSection n (syn n (synSection n y+z.val))=z.val
      rw [h]
      abel

/-- The expected fraction of zero-syndrome genomes. -/
def density (n : ℕ) : ℝ := 1/(2:ℝ)^k n

def codeInd (n : ℕ) (x : Genome n) : ℝ := if InCode n x then 1 else 0

private theorem codeInd_nonneg (n : ℕ) (x : Genome n) : 0≤codeInd n x := by
  unfold codeInd
  split <;> norm_num

private theorem codeInd_le_one (n : ℕ) (x : Genome n) : codeInd n x≤1 := by
  unfold codeInd
  split <;> norm_num

theorem expect_codeInd (n : ℕ) : (𝔼 x, codeInd n x) = density n := by
  have h := Fintype.expect_equiv (codeEquiv n) (codeInd n)
    (fun p : Syndrome n × {x : Genome n // InCode n x} ↦ (if p.1=0 then 1 else 0 : ℝ))
    (fun x ↦ rfl)
  rw [h,expect_prod]
  calc
    _ = 𝔼 y : Syndrome n, (if y=0 then 1 else 0:ℝ) := by
      apply Finset.expect_congr rfl
      intro y _
      exact Fintype.expect_const (ι := {x : Genome n // InCode n x}) (if y=0 then (1:ℝ) else 0)
    _ = _ := by simp [density]

private theorem density_pos (n : ℕ) : 0<density n := by unfold density; positivity

private theorem density_bound (n : ℕ) : density n≤2/((n:ℝ)+2) := by
  have hn := Nat.lt_pow_succ_log_self (b:=2) (by decide) (n+2)
  change n+2 < 2^(k n+1) at hn
  have hr : (n:ℝ)+2≤2*(2:ℝ)^k n := by
    exact_mod_cast (show n+2≤2*2^k n by simpa [pow_succ,mul_comm] using hn.le)
  unfold density
  apply (div_le_div_iff₀ (by positivity : 0<(2:ℝ)^k n) (by positivity : 0<(n:ℝ)+2)).mpr
  simpa using hr

theorem density_tendsto_zero : Tendsto density atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ (density_pos n).le) density_bound ?_
  simpa using (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))

/-- The first bit supplies a spatially correlated background fitness. -/
def bitFitness (n : ℕ) (x : Genome n) : ℝ := if x 0=0 then 0 else 1

private theorem bitFitness_nonneg (n : ℕ) (x : Genome n) : 0≤bitFitness n x := by
  unfold bitFitness
  split <;> norm_num

private theorem bitFitness_le_one (n : ℕ) (x : Genome n) : bitFitness n x≤1 := by
  unfold bitFitness
  split <;> norm_num

private theorem bitFitness_sq (n : ℕ) (x : Genome n) : bitFitness n x * bitFitness n x=bitFitness n x := by
  unfold bitFitness
  split <;> norm_num

/-- Distinct jitters in `[0, 1/(n+2))` prevent all fitness ties. -/
def jitter (n : ℕ) (x : Genome n) : ℝ :=
  ((Fintype.equivFin (Genome n) x).val:ℝ) / ((Fintype.card (Genome n):ℝ)*((n:ℝ)+2))

private theorem jitter_nonneg (n : ℕ) (x : Genome n) : 0≤jitter n x := by
  unfold jitter
  positivity

private theorem jitter_lt (n : ℕ) (x : Genome n) : jitter n x<1/((n:ℝ)+2) := by
  have h : ((Fintype.equivFin (Genome n) x).val:ℝ)<Fintype.card (Genome n) := by
    exact_mod_cast (Fintype.equivFin (Genome n) x).isLt
  unfold jitter
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  simpa using mul_lt_mul_of_pos_right h (show 0<(n:ℝ)+2 by positivity)

private theorem jitter_lt_one (n : ℕ) (x : Genome n) : jitter n x<1 :=
  (jitter_lt n x).trans_le (by rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) n])

private theorem jitter_injective (n : ℕ) : Function.Injective (jitter n) := by
  intro x y h
  apply (Fintype.equivFin (Genome n)).injective
  apply Fin.ext
  unfold jitter at h
  have he : ((Fintype.equivFin (Genome n) x).val:ℝ)=((Fintype.equivFin (Genome n) y).val:ℝ) :=
    (div_left_inj₀ (by positivity)).mp h
  exact_mod_cast he

/-- Lower-order background plus a two-unit bonus at codewords. -/
def baseFitness (n : ℕ) (x : Genome n) : ℝ :=
  bitFitness n x+2*codeInd n x+jitter n x

private theorem baseFitness_nonneg (n : ℕ) (x : Genome n) : 0≤baseFitness n x :=
  add_nonneg (add_nonneg (bitFitness_nonneg n x) (mul_nonneg (by norm_num) (codeInd_nonneg n x))) (jitter_nonneg n x)

private theorem baseFitness_lt_four (n : ℕ) (x : Genome n) : baseFitness n x<4 := by
  unfold baseFitness
  linarith only [bitFitness_le_one n x,codeInd_le_one n x,jitter_lt_one n x]

private theorem baseFitness_high {n : ℕ} {x : Genome n} (hx : InCode n x) : 2≤baseFitness n x := by
  simp only [baseFitness,codeInd,hx,ite_true,mul_one]
  linarith only [bitFitness_nonneg n x,jitter_nonneg n x]

private theorem baseFitness_low {n : ℕ} {x : Genome n} (hx : ¬InCode n x) : baseFitness n x<2 := by
  simp only [baseFitness,codeInd,hx,ite_false,mul_zero,add_zero]
  linarith only [bitFitness_le_one n x,jitter_lt_one n x]

private theorem baseFitness_ge_bit (n : ℕ) (x : Genome n) : bitFitness n x≤baseFitness n x := by
  unfold baseFitness
  linarith only [codeInd_nonneg n x,jitter_nonneg n x]

private theorem baseFitness_injective (n : ℕ) : Function.Injective (baseFitness n) := by
  intro x y h
  let height (z : Genome n) : ℕ := (if z 0=0 then 0 else 1)+2*(if InCode n z then 1 else 0)
  have hh (z : Genome n) : baseFitness n z=(height z:ℝ)+jitter n z := by
    simp [baseFitness,bitFitness,codeInd,height]
  rw [hh,hh] at h
  have he : height x=height y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have h1 : (height x:ℝ)+1≤height y := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith only [h,h1,jitter_lt_one n x,jitter_nonneg n y]
    · have h2 : (height y:ℝ)+1≤height x := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith only [h,h2,jitter_lt_one n y,jitter_nonneg n x]
  apply jitter_injective n
  simpa [he] using h


/-- Independent uniform translation and uniform two-point offset. -/
abbrev Seed (n : ℕ) := Genome n × Fin 2

def offset (b : Fin 2) : ℝ := 100*(b.val:ℝ)

/-- The random fitness landscape on binary genotypes of length `n+1`. -/
def fitness (n : ℕ) (ω : Seed n) (x : Genome n) : ℝ :=
  baseFitness n (x+ω.1)+offset ω.2

private theorem fitness_bounds (n : ℕ) (ω : Seed n) (x : Genome n) :
    offset ω.2≤fitness n ω x ∧ fitness n ω x≤offset ω.2+4 := by
  unfold fitness
  constructor
  · linarith only [baseFitness_nonneg n (x+ω.1)]
  · linarith only [baseFitness_lt_four n (x+ω.1)]

private theorem fitness_nonneg (n : ℕ) (ω : Seed n) (x : Genome n) : 0≤fitness n ω x :=
  (by unfold offset; positivity : 0≤offset ω.2).trans (fitness_bounds n ω x).1

private theorem fitness_injective (n : ℕ) (ω : Seed n) : Function.Injective (fitness n ω) := by
  intro x y h
  apply add_right_cancel (b:=ω.1)
  apply baseFitness_injective n
  unfold fitness at h
  linarith only [h]

private theorem fitness_high {n : ℕ} {ω : Seed n} {x : Genome n} (h : InCode n (x+ω.1)) :
    2+offset ω.2≤fitness n ω x := by
  unfold fitness
  linarith only [baseFitness_high h]

private theorem fitness_low {n : ℕ} {ω : Seed n} {x : Genome n} (h : ¬InCode n (x+ω.1)) :
    fitness n ω x<2+offset ω.2 := by
  unfold fitness
  linarith only [baseFitness_low h]

private theorem flip_add {n : ℕ} (x u : Genome n) (i : Fin (n+1)) :
    flip (x+u) i=flip x i+u := by
  unfold flip
  abel

private theorem adj_translate {n : ℕ} {x y : Genome n} (u : Genome n) (h : Adj x y) :
    Adj (x+u) (y+u) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,(flip_add x u i).symm⟩

private theorem translated_code_independent {n : ℕ} {ω : Seed n} {x y : Genome n}
    (hx : InCode n (x+ω.1)) (hxy : Adj x y) : ¬InCode n (y+ω.1) :=
  code_independent hx (adj_translate ω.1 hxy)

private theorem translated_code_dominates {n : ℕ} {ω : Seed n} {x : Genome n}
    (hx : ¬InCode n (x+ω.1)) : ∃ i, InCode n (flip x i+ω.1) := by
  obtain ⟨y,⟨i,rfl⟩,hy⟩ := code_dominates hx
  rw [flip_add] at hy
  exact ⟨i,hy⟩

/-- Strict local optimum in the sense of Rosenberg's Section 2. -/
@[expose] def LocalOptimum {n : ℕ} (f : Genome n→ℝ) (x : Genome n) : Prop :=
  ∀ y, Adj x y → f y<f x

theorem fitness_optimum_iff (n : ℕ) (ω : Seed n) (x : Genome n) :
    LocalOptimum (fitness n ω) x ↔ InCode n (x+ω.1) := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨i,hi⟩ := translated_code_dominates hx
    have hu := fitness_high hi
    have hl := fitness_low hx
    have hbad := h (flip x i) ⟨i,rfl⟩
    linarith only [hu,hl,hbad]
  · intro hx y hxy
    exact (fitness_low (translated_code_independent hx hxy)).trans_le (fitness_high hx)

/-- An adaptive walk using the maximum-fitness adjacent genome at every step. It stops at
its first local optimum. The steps in this example all strictly increase fitness. -/
inductive GreedyWalk {n : ℕ} (f : Genome n→ℝ) : Genome n → ℕ → Prop
  | stop {x} (opt : LocalOptimum f x) : GreedyWalk f x 0
  | step {x y l} (nonopt : ¬LocalOptimum f x) (adj : Adj x y)
      (best : ∀ z, Adj x z → f z≤f y) (increase : f x<f y)
      (tail : GreedyWalk f y l) : GreedyWalk f x (l+1)

/-- A gradient adaptive walk has length zero at codewords and one elsewhere. -/
def walkLength (n : ℕ) (ω : Seed n) (x : Genome n) : ℕ :=
  if InCode n (x+ω.1) then 0 else 1

theorem greedy_walk (n : ℕ) (ω : Seed n) (x : Genome n) :
    GreedyWalk (fitness n ω) x (walkLength n ω x) := by
  by_cases hx : InCode n (x+ω.1)
  · rw [walkLength,ite_eq_left hx]
    exact .stop ((fitness_optimum_iff n ω x).2 hx)
  · rw [walkLength,ite_eq_right hx]
    obtain ⟨j,hj⟩ := translated_code_dominates hx
    obtain ⟨i,_,hi⟩ := (Finset.univ : Finset (Fin (n+1))).exists_max_image
      (fun i ↦ fitness n ω (flip x i)) Finset.univ_nonempty
    have hmax (k : Fin (n+1)) : fitness n ω (flip x k)≤fitness n ω (flip x i) :=
      hi k (Finset.mem_univ _)
    have hc : InCode n (flip x i+ω.1) := by
      by_contra hnc
      have hhigh := fitness_high hj
      have hlow := fitness_low hnc
      linarith only [hmax j,hhigh,hlow]
    refine .step (fun h ↦ hx ((fitness_optimum_iff n ω x).1 h)) ⟨i,rfl⟩ ?_
      ((fitness_low hx).trans_le (fitness_high hc)) (.stop ((fitness_optimum_iff n ω _).2 hc))
    rintro z ⟨k,rfl⟩
    exact hmax k

open scoped Classical in
/-- The fraction of genomes that are strict local optima. -/
@[expose] def optimumFraction {n : ℕ} (f : Genome n→ℝ) : ℝ :=
  𝔼 x, if LocalOptimum f x then 1 else 0

theorem optimumFraction_eq (n : ℕ) (ω : Seed n) : optimumFraction (fitness n ω)=density n := by
  unfold optimumFraction
  simp only [fitness_optimum_iff]
  change (𝔼 x, codeInd n (x+ω.1))=density n
  rw [expect_add_right,expect_codeInd]

/-- Exact mean number of steps for a uniformly chosen initial genome in each realization. -/
theorem mean_walkLength_eq (n : ℕ) (ω : Seed n) :
    (𝔼 x, (walkLength n ω x:ℝ))=1-density n := by
  have he : (𝔼 x, (walkLength n ω x:ℝ))=(𝔼 x, (1-codeInd n (x+ω.1))) := by
    apply Finset.expect_congr rfl
    intro x _
    by_cases hx : InCode n (x+ω.1) <;> simp [walkLength,codeInd,hx]
  rw [he,Finset.expect_sub_distrib,Fintype.expect_const,expect_add_right,expect_codeInd]

/-- Uniform translation gives exactly equal fitness distributions at any two genotypes.
Equality of averages of every real test function is equivalent to equality of the
probability laws for finite random fields. -/
theorem identical_marginals (n : ℕ) (x y : Genome n) (test : ℝ→ℝ) :
    (𝔼 ω, test (fitness n ω x))=𝔼 ω, test (fitness n ω y) := by
  let e : Seed n ≃ Seed n := Equiv.prodCongr (Equiv.addRight (x-y)) (Equiv.refl _)
  apply Fintype.expect_equiv e
  intro ω
  have h : y+(e ω).1=x+ω.1 := by change y+(ω.1+(x-y))=x+ω.1; abel
  unfold fitness
  rw [h,show (e ω).2=ω.2 by rfl]

/-- Expected local-optimum fraction over random landscapes. -/
def expectedOptimumFraction (n : ℕ) : ℝ := 𝔼 ω, optimumFraction (fitness n ω)

/-- Expected walk length over random landscapes and uniform starting genomes. -/
def expectedWalkLength (n : ℕ) : ℝ := 𝔼 ω, 𝔼 x, (walkLength n ω x:ℝ)

theorem expectedOptimumFraction_eq (n : ℕ) : expectedOptimumFraction n=density n := by
  simp [expectedOptimumFraction,optimumFraction_eq]

theorem expectedWalkLength_eq (n : ℕ) : expectedWalkLength n=1-density n := by
  simp [expectedWalkLength,mean_walkLength_eq]

theorem expectedOptimumFraction_tendsto_zero : Tendsto expectedOptimumFraction atTop (𝓝 0) := by
  simpa [funext expectedOptimumFraction_eq] using density_tendsto_zero

theorem expectedWalkLength_tendsto_one : Tendsto expectedWalkLength atTop (𝓝 1) := by
  have h : Tendsto (fun n ↦ 1-density n) atTop (𝓝 (1-0)) := tendsto_const_nhds.sub density_tendsto_zero
  simpa [funext expectedWalkLength_eq] using h


/-- Covariance with respect to the uniform law on a finite sample space. -/
@[expose] def covariance {α : Type*} [Fintype α] (f g : α→ℝ) : ℝ :=
  (𝔼 i, f i*g i)-(𝔼 i, f i)*(𝔼 i, g i)

/-- Pearson's correlation coefficient. Positive variances are required when using it. -/
@[expose] def pearson {α : Type*} [Fintype α] (f g : α→ℝ) : ℝ :=
  covariance f g / Real.sqrt (covariance f f*covariance g g)

/-- The two variables have nonzero variances and positive correlation. -/
@[expose] def PositivelyCorrelated {α : Type*} [Fintype α] (f g : α→ℝ) : Prop :=
  0<covariance f f ∧ 0<covariance g g ∧ 0<pearson f g

private theorem positivelyCorrelated_of_covariance_pos {α : Type*} [Fintype α] {f g : α→ℝ}
    (hf : 0<covariance f f) (hg : 0<covariance g g) (hfg : 0<covariance f g) :
    PositivelyCorrelated f g :=
  ⟨hf,hg,div_pos hfg (Real.sqrt_pos.2 (mul_pos hf hg))⟩

private theorem offset_nonneg (b : Fin 2) : 0≤offset b := by unfold offset; positivity

private theorem mean_offset : (𝔼 b : Fin 2, offset b)=50 := by
  norm_num [Fintype.expect_eq_sum_div_card,Fin.sum_univ_two,offset]

private theorem mean_offset_sq : (𝔼 b : Fin 2, offset b*offset b)=5000 := by
  norm_num [Fintype.expect_eq_sum_div_card,Fin.sum_univ_two,offset]

/-- A large common independent random fitness offset guarantees positive ensemble
covariance, without changing any within-landscape fitness comparisons. -/
private theorem covariance_offset_pos {α : Type*} [Fintype α] [Nonempty α]
    (f g : α×Fin 2→ℝ)
    (hf : ∀ p, offset p.2≤f p ∧ f p≤offset p.2+4)
    (hg : ∀ p, offset p.2≤g p ∧ g p≤offset p.2+4) : 0<covariance f g := by
  have f_nonneg (p : α×Fin 2) : 0≤f p := (offset_nonneg p.2).trans (hf p).1
  have g_nonneg (p : α×Fin 2) : 0≤g p := (offset_nonneg p.2).trans (hg p).1
  have f_mean : (𝔼 p, f p)≤54 := calc
    _ ≤ 𝔼 p : α×Fin 2, (offset p.2+4) := expect_mono fun p ↦ (hf p).2
    _ = 54 := by rw [expect_prod]; norm_num [Finset.expect_add_distrib,mean_offset]
  have g_mean : (𝔼 p, g p)≤54 := calc
    _ ≤ 𝔼 p : α×Fin 2, (offset p.2+4) := expect_mono fun p ↦ (hg p).2
    _ = 54 := by rw [expect_prod]; norm_num [Finset.expect_add_distrib,mean_offset]
  have hprod : 5000≤𝔼 p, f p*g p := calc
    _ = 𝔼 p : α×Fin 2, offset p.2*offset p.2 := by rw [expect_prod]; simp [mean_offset_sq]
    _ ≤ _ := expect_mono fun p ↦
      mul_le_mul (hf p).1 (hg p).1 (offset_nonneg p.2) (f_nonneg p)
  have hm : (𝔼 p, f p)*(𝔼 p, g p)≤(54:ℝ)*54 :=
    mul_le_mul f_mean g_mean (expect_nonneg g g_nonneg) (by norm_num)
  unfold covariance
  linarith only [hprod,hm]

/-- A uniformly chosen ordered adjacent pair: choose a uniform genome and independently
choose a uniform coordinate to flip. Each ordered one-mutation edge is represented once. -/
abbrev Edge (n : ℕ) := Genome n × Fin (n+1)

/-- Independent uniform translation, ordered edge, and common offset. -/
abbrev Sample (n : ℕ) := (Genome n × Edge n) × Fin 2

/-- Fitness at the first endpoint of a random oriented edge in a random landscape. -/
@[expose] def firstFitness {n : ℕ} (F : Seed n→Genome n→ℝ) (p : Sample n) : ℝ :=
  F (p.1.1,p.2) p.1.2.1

/-- Fitness at the second endpoint, in the same random landscape. -/
@[expose] def secondFitness {n : ℕ} (F : Seed n→Genome n→ℝ) (p : Sample n) : ℝ :=
  F (p.1.1,p.2) (flip p.1.2.1 p.1.2.2)

theorem ensemble_correlation_positive (n : ℕ) :
    PositivelyCorrelated (firstFitness (fitness n)) (secondFitness (fitness n)) := by
  let f := firstFitness (fitness n)
  let g := secondFitness (fitness n)
  have hf (p : Sample n) : offset p.2≤f p ∧ f p≤offset p.2+4 :=
    fitness_bounds n (p.1.1,p.2) p.1.2.1
  have hg (p : Sample n) : offset p.2≤g p ∧ g p≤offset p.2+4 :=
    fitness_bounds n (p.1.1,p.2) (flip p.1.2.1 p.1.2.2)
  exact positivelyCorrelated_of_covariance_pos (covariance_offset_pos f f hf hf)
    (covariance_offset_pos g g hg hg) (covariance_offset_pos f g hf hg)


/-- Even for a fixed pair of genotypes, the ensemble fitness correlation is positive.
This strengthens the correlation hypothesis for uniformly sampled adjacent pairs. -/
theorem fixed_pair_correlation_positive (n : ℕ) (x y : Genome n) :
    PositivelyCorrelated (fun ω : Seed n ↦ fitness n ω x) (fun ω : Seed n ↦ fitness n ω y) := by
  let f (ω : Seed n) := fitness n ω x
  let g (ω : Seed n) := fitness n ω y
  have hf (ω : Seed n) : offset ω.2≤f ω ∧ f ω≤offset ω.2+4 := fitness_bounds n ω x
  have hg (ω : Seed n) : offset ω.2≤g ω ∧ g ω≤offset ω.2+4 := fitness_bounds n ω y
  exact positivelyCorrelated_of_covariance_pos (covariance_offset_pos f f hf hf)
    (covariance_offset_pos g g hg hg) (covariance_offset_pos f g hf hg)

/-- The edge sampling space is in bijection with all ordered one-mutation adjacent pairs. -/
def edgeEquiv (n : ℕ) : Edge n ≃ {p : Genome n × Genome n // Adj p.1 p.2} where
  toFun p := ⟨(p.1,flip p.1 p.2),⟨p.2,rfl⟩⟩
  invFun p := (p.val.1,Classical.choose p.property)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change Classical.choose (show Adj p.1 (flip p.1 p.2) from ⟨p.2,rfl⟩)=p.2
      apply flip_injective p.1
      exact (Classical.choose_spec (show Adj p.1 (flip p.1 p.2) from ⟨p.2,rfl⟩)).symm
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (Classical.choose_spec p.property).symm

theorem adjacent_fitness_ne (n : ℕ) (ω : Seed n) {x y : Genome n} (h : Adj x y) :
    fitness n ω x≠fitness n ω y := by
  obtain ⟨i,rfl⟩ := h
  exact fun he ↦ flip_ne_self x i ((fitness_injective n ω he).symm)

private theorem bitFitness_flip_zero (n : ℕ) (x : Genome n) :
    bitFitness n (flip x 0)=1-bitFitness n x := by
  unfold bitFitness
  change (if x 0+basisBit (0:Fin (n+1)) 0=0 then (0:ℝ) else 1) = _
  rw [show basisBit (0:Fin (n+1)) 0=1 by simp [basisBit]]
  rcases bit_cases (x 0) with hx|hx
  · simp [hx]
  · simp [hx,show (1:ZMod 2)+1=0 by decide]

private theorem bitFitness_flip_ne (n : ℕ) (x : Genome n) (i : Fin (n+1)) (hi : i≠0) :
    bitFitness n (flip x i)=bitFitness n x := by
  simp [bitFitness,flip,basisBit,Pi.single_eq_of_ne (Ne.symm hi)]

private theorem mean_bit (n : ℕ) : (𝔼 x, bitFitness n x)=1/2 := by
  have h := expect_add_right (bitFitness n) (basisBit (0:Fin (n+1)))
  change (𝔼 x, bitFitness n (flip x 0)) = 𝔼 x, bitFitness n x at h
  simp_rw [bitFitness_flip_zero] at h
  rw [Finset.expect_sub_distrib,Fintype.expect_const] at h
  linarith only [h]

private theorem expect_edge_left {n : ℕ} (f : Genome n→ℝ) :
    (𝔼 p : Edge n, f p.1)=𝔼 x, f x := by
  rw [expect_prod]
  simp

private theorem expect_edge_right {n : ℕ} (f : Genome n→ℝ) :
    (𝔼 p : Edge n, f (flip p.1 p.2))=𝔼 x, f x := by
  rw [expect_prod,Finset.expect_comm]
  have h (i : Fin (n+1)) : (𝔼 x, f (flip x i))=𝔼 x, f x := expect_add_right f (basisBit i)
  simp [h]

private theorem mean_adjacent_bit_product (n : ℕ) :
    (𝔼 p : Edge n, bitFitness n p.1*bitFitness n (flip p.1 p.2))=1/2-(1/2)/((n:ℝ)+1) := by
  rw [expect_prod,Finset.expect_comm]
  have h (i : Fin (n+1)) : (𝔼 x, bitFitness n x*bitFitness n (flip x i))=
      (if i=0 then 0 else 1/2:ℝ) := by
    by_cases hi : i=0
    · subst i
      have he (x : Genome n) : bitFitness n x*bitFitness n (flip x 0)=0 := by
        rw [bitFitness_flip_zero]
        unfold bitFitness
        split <;> norm_num
      simp [he]
    · simp [bitFitness_flip_ne n _ i hi,bitFitness_sq,hi,mean_bit]
  simp_rw [h]
  have he : (fun i : Fin (n+1) ↦ if i=0 then 0 else (1/2:ℝ)) =
      fun i ↦ (1/2:ℝ)-(if i=0 then 1/2 else 0) := by
    funext i
    split <;> norm_num
  rw [he,Finset.expect_sub_distrib,Fintype.expect_const]
  simp [NNRat.smul_def,div_eq_mul_inv,mul_comm]

private theorem mean_base_bound (n : ℕ) (hn : 100≤n) :
    (𝔼 x, baseFitness n x)≤11/20 := by
  have hn' : (100:ℝ)≤n := by exact_mod_cast hn
  have hd : density n≤1/50 := (density_bound n).trans (by
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+2)).mpr
    linarith only [hn'])
  have hj : (𝔼 x, jitter n x)≤1/100 := expect_le_const fun x ↦ (jitter_lt n x).le.trans (by
    apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+2)).mpr
    linarith only [hn'])
  unfold baseFitness
  simp_rw [Finset.expect_add_distrib,← Finset.mul_expect,expect_codeInd,mean_bit]
  linarith only [hd,hj]

private theorem mean_edge_product_lower (n : ℕ) (hn : 100≤n) :
    (49:ℝ)/100≤𝔼 p : Edge n, baseFitness n p.1*baseFitness n (flip p.1 p.2) := by
  have hn' : (100:ℝ)≤n := by exact_mod_cast hn
  calc
    _ ≤ 1/2-(1/2)/((n:ℝ)+1) := by
      have h : (1/2:ℝ)/((n:ℝ)+1)≤1/100 := by
        apply (div_le_iff₀ (by positivity : 0<(n:ℝ)+1)).mpr
        linarith only [hn']
      linarith only [h]
    _ = _ := (mean_adjacent_bit_product n).symm
    _ ≤ _ := expect_mono fun p ↦ mul_le_mul (baseFitness_ge_bit n p.1)
      (baseFitness_ge_bit n (flip p.1 p.2)) (bitFitness_nonneg n _) (baseFitness_nonneg n _)

private theorem mean_base_sq_lower (n : ℕ) :
    (1:ℝ)/2≤𝔼 x, baseFitness n x*baseFitness n x := by
  calc
    _ = 𝔼 x, bitFitness n x := (mean_bit n).symm
    _ = 𝔼 x, bitFitness n x*bitFitness n x := by simp [bitFitness_sq]
    _ ≤ _ := expect_mono fun x ↦ mul_le_mul (baseFitness_ge_bit n x) (baseFitness_ge_bit n x)
      (bitFitness_nonneg n x) (baseFitness_nonneg n x)

private theorem base_corr (n : ℕ) (hn : 100≤n) :
    PositivelyCorrelated (fun p : Edge n ↦ baseFitness n p.1)
      (fun p : Edge n ↦ baseFitness n (flip p.1 p.2)) := by
  have hu := mean_base_bound n hn
  have hl := expect_nonneg (baseFitness n) (baseFitness_nonneg n)
  have hm : (𝔼 x, baseFitness n x)*(𝔼 x, baseFitness n x)≤(11/20:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul hu hu hl (by norm_num)
  have hp := mean_edge_product_lower n hn
  have hs := mean_base_sq_lower n
  apply positivelyCorrelated_of_covariance_pos
  · unfold covariance
    rw [expect_edge_left (fun x : Genome n ↦ baseFitness n x*baseFitness n x),expect_edge_left (baseFitness n)]
    linarith only [hs,hm]
  · unfold covariance
    rw [expect_edge_right (fun x : Genome n ↦ baseFitness n x*baseFitness n x),expect_edge_right (baseFitness n)]
    linarith only [hs,hm]
  · unfold covariance
    rw [expect_edge_left,expect_edge_right]
    linarith only [hp,hm]

private theorem covariance_add_const {α : Type*} [Fintype α] [Nonempty α]
    (f g : α→ℝ) (c : ℝ) :
    covariance (fun x ↦ f x+c) (fun x ↦ g x+c)=covariance f g := by
  unfold covariance
  have he : (fun x ↦ (f x+c)*(g x+c)) = fun x ↦ f x*g x+c*f x+c*g x+c*c := by
    funext x
    ring
  rw [he]
  simp_rw [Finset.expect_add_distrib,← Finset.mul_expect,Fintype.expect_const]
  ring

private theorem covariance_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f g : β→ℝ) : covariance (fun x ↦ f (e x)) (fun x ↦ g (e x))=covariance f g := by
  unfold covariance
  have hf := Fintype.expect_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl)
  have hg := Fintype.expect_equiv e (fun x ↦ g (e x)) g (fun _ ↦ rfl)
  have hfg := Fintype.expect_equiv e (fun x ↦ f (e x)*g (e x)) (fun x ↦ f x*g x) (fun _ ↦ rfl)
  rw [hf,hg,hfg]

/-- The counterexample also has positive spatial fitness correlation within *every* realized
landscape for sufficiently long genomes. This property is independent of the common offset. -/
theorem spatial_correlation_positive (n : ℕ) (hn : 100≤n) (ω : Seed n) :
    PositivelyCorrelated (fun p : Edge n ↦ fitness n ω p.1)
      (fun p : Edge n ↦ fitness n ω (flip p.1 p.2)) := by
  let e : Edge n ≃ Edge n := Equiv.prodCongr (Equiv.addRight ω.1) (Equiv.refl _)
  let f : Edge n→ℝ := fun p ↦ baseFitness n p.1
  let g : Edge n→ℝ := fun p ↦ baseFitness n (flip p.1 p.2)
  have hleft : (fun p : Edge n ↦ fitness n ω p.1)=fun p ↦ f (e p)+offset ω.2 := rfl
  have hright : (fun p : Edge n ↦ fitness n ω (flip p.1 p.2))=fun p ↦ g (e p)+offset ω.2 := by
    funext p
    change baseFitness n (flip p.1 p.2+ω.1)+offset ω.2 =
      baseFitness n (flip (p.1+ω.1) p.2)+offset ω.2
    rw [flip_add]
  obtain ⟨hf,hg,hfg⟩ := base_corr n hn
  rw [hleft,hright]
  refine positivelyCorrelated_of_covariance_pos ?_ ?_ ?_
  · simpa only [covariance_add_const,covariance_equiv] using hf
  · simpa only [covariance_add_const,covariance_equiv] using hg
  · have hc : 0<covariance f g := by
      change 0<covariance f g / Real.sqrt (covariance f f*covariance g g) at hfg
      exact (div_pos_iff_of_pos_right (Real.sqrt_pos.2 (mul_pos hf hg))).mp hfg
    simpa only [covariance_add_const,covariance_equiv] using hc


/-- There is a unique maximum-fitness neighbor whenever a step is taken, since the
constructed landscapes have no ties. -/
theorem greedy_choice_unique (n : ℕ) (ω : Seed n) {x y z : Genome n}
    (hy : Adj x y) (hz : Adj x z)
    (hbestY : ∀ w, Adj x w → fitness n ω w≤fitness n ω y)
    (hbestZ : ∀ w, Adj x w → fitness n ω w≤fitness n ω z) : y=z :=
  fitness_injective n ω (le_antisymm (hbestZ y hy) (hbestY z hz))

/-- A finite random-field family on binary sequences of lengths `n+1`. Every seed has
uniform probability. The random starting point is sampled independently and uniformly. -/
abbrev FitnessFamily := (n : ℕ) → Seed n → Genome n → ℝ
abbrev LengthFamily := (n : ℕ) → Seed n → Genome n → ℕ

@[expose] def meanOptimumFraction (F : FitnessFamily) (n : ℕ) : ℝ :=
  𝔼 ω, optimumFraction (F n ω)

@[expose] def meanLength (L : LengthFamily) (n : ℕ) : ℝ := 𝔼 ω, 𝔼 x, (L n ω x:ℝ)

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
@[expose] def RevisedOrrFiniteGradientClaim : Prop :=
  ∀ (F : FitnessFamily) (L : LengthFamily),
    SatisfiesRosenbergHypotheses F →
    (∀ n ω x, GreedyWalk (F n ω) x (L n ω x)) →
    ∀ ε>0, ∃ N : ℕ, ∀ n≥N, Real.exp 1-1-ε ≤ meanLength L n

theorem fitness_satisfies_hypotheses : SatisfiesRosenbergHypotheses fitness := by
  refine ⟨fitness_nonneg, ?_,expectedOptimumFraction_tendsto_zero,identical_marginals,?_⟩
  · intro n ω x y h
    exact adjacent_fitness_ne n ω h
  · intro n
    obtain ⟨hX,hY,hXY⟩ := ensemble_correlation_positive n
    exact ⟨hX,hY,hXY.le⟩

/-- There is a single positive gap below the proposed bound at every positive sequence
length, rather than just on a subsequence. -/
theorem uniform_violation : ∃ ε>0, ∀ n, meanLength walkLength n<Real.exp 1-1-ε := by
  let ε : ℝ := (Real.exp 1-2)/2
  have he : 0<ε := by dsimp [ε]; linarith only [Real.exp_one_gt_two]
  refine ⟨ε,he,fun n ↦ ?_⟩
  change expectedWalkLength n<Real.exp 1-1-ε
  rw [expectedWalkLength_eq]
  dsimp [ε]
  linarith only [Real.exp_one_gt_two,density_pos n]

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
    ∃ ε>0, ∀ n, meanLength L n<Real.exp 1-1-ε :=
  ⟨fitness,walkLength,fitness_satisfies_hypotheses,greedy_walk,ensemble_correlation_positive,
    spatial_correlation_positive,expectedWalkLength_tendsto_one,uniform_violation⟩

/-- Rosenberg's revised Orr conjecture fails even for the binary finite gradient case. -/
theorem revised_orr_false : ¬RevisedOrrFiniteGradientClaim := by
  intro h
  unfold RevisedOrrFiniteGradientClaim at h
  obtain ⟨F,L,hF,hL,_,_,_,ε,hε,hbad⟩ := counterexample
  obtain ⟨N,hN⟩ := h F L hF hL ε hε
  exact (not_lt_of_ge (hN N le_rfl)) (hbad N)

end
end RevisedOrr
