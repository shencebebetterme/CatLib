/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:20:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockFrame
public import CatLib.FusionCategory.Frobenius.TracePairing
public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct

/-! # Nonarchimedean norms for a finite family of blocks

Give each Hom space its coordinate maximum norm. A finite table of
structure constants then controls any fixed bilinear operation. To test
the reverse trace estimate, represent a maximizing coordinate by a map
in the opposite direction using the trace pairing on a biproduct.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BlockNorm
open CategoryTheory MonoidalCategory Limits FusionCenter Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] (v : AbsoluteValue k ℝ≥0)

section Coordinates
variable {E D G : Type*} [AddCommGroup E] [Module k E] [Module.Finite k E]
    [AddCommGroup D] [Module k D] [Module.Finite k D] [AddCommGroup G] [Module k G]

/-- The maximum of all absolute values of coordinates, zero on the zero space. -/
def coordNorm (x : E) : ℝ≥0 :=
  Finset.univ.sup fun i => v ((finBasis k E).repr x i)

theorem coord_le (x : E) (i) : v ((finBasis k E).repr x i) ≤ coordNorm v x :=
  Finset.le_sup (f := fun i => v ((finBasis k E).repr x i)) (Finset.mem_univ i)

theorem coordNorm_zero : coordNorm v (0 : E) = 0 := by
  simp [coordNorm]

theorem coordNorm_max (x : E) (hx : x ≠ 0) :
    ∃ i, coordNorm v x = v ((finBasis k E).repr x i) := by
  have he : (Finset.univ : Finset (Fin (finrank k E))).Nonempty := by
    by_contra h
    apply hx
    rw [← (finBasis k E).sum_repr x, Finset.not_nonempty_iff_eq_empty.mp h,
      Finset.sum_empty]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ he (fun i => v ((finBasis k E).repr x i))
  exact ⟨i, hi⟩

theorem coordNorm_pos (x : E) (hx : x ≠ 0) : 0 < coordNorm v x := by
  by_contra! h
  apply hx
  apply (finBasis k E).repr.injective
  ext i
  rw [map_zero, Finsupp.zero_apply]
  exact v.eq_zero.mp (nonpos_iff_eq_zero.mp ((coord_le v x i).trans h))

theorem coordNorm_add (hv : IsNonarchimedean v) (x y : E) :
    coordNorm v (x + y) ≤ max (coordNorm v x) (coordNorm v y) := by
  apply Finset.sup_le
  intro i _
  rw [map_add, Finsupp.add_apply]
  exact (hv _ _).trans (max_le_max (coord_le v x i) (coord_le v y i))

theorem coordNorm_smul (a : k) (x : E) : coordNorm v (a • x) = v a * coordNorm v x := by
  have h (i) : v ((finBasis k E).repr (a • x) i) = v a * v ((finBasis k E).repr x i) := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rw [h]
    exact mul_le_mul_right (coord_le v x i) _
  · by_cases hx : x = 0
    · simp [hx, coordNorm_zero]
    obtain ⟨i, hi⟩ := coordNorm_max v x hx
    rw [hi, ← h]
    exact coord_le v _ _

private theorem sum_bound {ι : Type*} [Fintype ι] (q : G → ℝ≥0)
    (hz : q 0 = 0) (ha : ∀ x y, q (x + y) ≤ max (q x) (q y))
    (f : ι → G) (r : ℝ≥0) (hf : ∀ i, q (f i) ≤ r) : q (∑ i, f i) ≤ r := by
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [hz]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha _ _).trans (max_le (hf i) ih)

/-- The largest value of the operation on pairs of basis vectors. -/
def table (q : G → ℝ≥0) (L : E →ₗ[k] D →ₗ[k] G) : ℝ≥0 :=
  Finset.univ.sup fun ij : Fin (finrank k E) × Fin (finrank k D) =>
    q (L (finBasis k E ij.1) (finBasis k D ij.2))

theorem bilinear_le (q : G → ℝ≥0) (hz : q 0 = 0)
    (ha : ∀ x y, q (x + y) ≤ max (q x) (q y))
    (hs : ∀ (a : k) x, q (a • x) = v a * q x)
    (L : E →ₗ[k] D →ₗ[k] G) (x : E) (y : D) :
    q (L x y) ≤ table q L * (coordNorm v x * coordNorm v y) := by
  conv_lhs => rw [← (finBasis k E).sum_repr x, ← (finBasis k D).sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine sum_bound q hz ha _ _ fun j => ?_
  rw [Finset.smul_sum]
  refine sum_bound q hz ha _ _ fun i => ?_
  rw [hs, hs, ← mul_assoc, mul_comm, mul_comm (v ((finBasis k D).repr y j))]
  have h : q (L (finBasis k E i) (finBasis k D j)) ≤ table q L :=
    Finset.le_sup (f := fun ij : Fin (finrank k E) × Fin (finrank k D) =>
      q (L (finBasis k E ij.1) (finBasis k D ij.2)))
      (Finset.mem_univ (i, j))
  exact mul_le_mul' h (mul_le_mul' (coord_le v x i) (coord_le v y j))

end Coordinates

variable {C : Type*} [Category* C] [FusionCategory k C] [IsAlgClosed k]
    (p : PivotalStructure C)

/-- Every functional on a rectangular Hom space is evaluation of the
pivotal trace against an opposite morphism. -/
theorem exists_trace_test {X Y : C} (L : (X ⟶ Y) →ₗ[k] k) :
    ∃ g : Y ⟶ X, ∀ f : X ⟶ Y, comparisonTrace k p.iso X (f ≫ g) = L f := by
  let e : (X ⊞ Y ⟶ X ⊞ Y) →ₗ[k] (X ⟶ Y) :=
    (Linear.rightComp k X biprod.snd).comp (Linear.leftComp k (X ⊞ Y) biprod.inl)
  obtain ⟨h, hh⟩ := (tracePairingEquiv k p (X ⊞ Y)).surjective (L.comp e)
  refine ⟨biprod.inr ≫ h ≫ biprod.fst, fun f => ?_⟩
  have t := LinearMap.congr_fun hh (biprod.fst ≫ f ≫ biprod.inr)
  change comparisonTrace k p.iso (X ⊞ Y) ((biprod.fst ≫ f ≫ biprod.inr) ≫ h) =
    L ((biprod.inl ≫ biprod.fst ≫ f ≫ biprod.inr) ≫ biprod.snd) at t
  rw [biprod.inl_fst_assoc, Category.assoc f, biprod.inr_snd, Category.comp_id,
    Category.assoc, comparisonTrace_cyclic] at t
  simpa only [Category.assoc] using t

variable {I : Type*} [Fintype I] (F : I → C)

/-- An opposite map testing a specified coordinate of a rectangular block. -/
def tester (X Y : C) (i : Fin (finrank k (X ⟶ Y))) : Y ⟶ X :=
  (exists_trace_test p ((finBasis k (X ⟶ Y)).coord i)).choose

theorem tester_apply {X Y : C} (f : X ⟶ Y) (i) :
    comparisonTrace k p.iso X (f ≫ tester p X Y i) =
      (finBasis k (X ⟶ Y)).repr f i :=
  (exists_trace_test p ((finBasis k (X ⟶ Y)).coord i)).choose_spec f

/-- A single constant bounds all multiplication and trace tables and all testers. -/
theorem bounds :
    ∃ K : ℝ≥0, 1 ≤ K ∧
      (∀ i j l, table (coordNorm v) (Linear.comp (S := k) (F i) (F j) (F l)) ≤ K) ∧
      (∀ i j, table v ((Linear.comp (S := k) (F i) (F j) (F i)).compr₂
        (comparisonTrace k p.iso (F i))) ≤ K) ∧
      (∀ i j r, coordNorm v (tester p (F i) (F j) r) ≤ K) := by
  obtain ⟨a, ha⟩ := Finite.exists_le fun t : I × I × I =>
    table (coordNorm v) (Linear.comp (S := k) (F t.1) (F t.2.1) (F t.2.2))
  obtain ⟨b, hb⟩ := Finite.exists_le fun t : I × I =>
    table v ((Linear.comp (S := k) (F t.1) (F t.2) (F t.1)).compr₂
      (comparisonTrace k p.iso (F t.1)))
  obtain ⟨c, hc⟩ := Finite.exists_le fun t : Σ ij : I × I, Fin (finrank k (F ij.1 ⟶ F ij.2)) =>
    coordNorm v (tester p (F t.1.1) (F t.1.2) t.2)
  refine ⟨max (max 1 a) (max b c), ?_, ?_, ?_, ?_⟩
  · exact le_max_of_le_left (le_max_left _ _)
  · exact fun i j l => le_max_of_le_left (le_max_of_le_right (ha (i, j, l)))
  · exact fun i j => le_max_of_le_right (le_max_of_le_left (hb (i, j)))
  · exact fun i j r => le_max_of_le_right (le_max_of_le_right (hc ⟨(i, j), r⟩))

/-- The fixed-block estimates of §6 for any finite family of objects. -/
def ofFinite (F : I → C) (p : PivotalStructure C) (v : AbsoluteValue k ℝ≥0)
    (hv : IsNonarchimedean v) : BlockNorm F p v where
  q := fun {_ _} f => coordNorm v f
  K := (bounds v p F).choose
  one_le := (bounds v p F).choose_spec.1
  nonarch := hv
  pos := coordNorm_pos v
  zero := coordNorm_zero v
  add_le := coordNorm_add v hv
  scalar := coordNorm_smul v
  comp_le := by
    intro i j l f g
    exact (bilinear_le v (coordNorm v) (coordNorm_zero v) (coordNorm_add v hv)
      (coordNorm_smul v) (Linear.comp (S := k) (F i) (F j) (F l)) f g).trans
      (mul_le_mul_left ((bounds v p F).choose_spec.2.1 i j l) _)
  trace_le := by
    intro i j f g
    exact (bilinear_le v v (map_zero v) hv (fun a x => map_mul v a x)
      ((Linear.comp (S := k) (F i) (F j) (F i)).compr₂
        (comparisonTrace k p.iso (F i))) f g).trans
      (mul_le_mul_left ((bounds v p F).choose_spec.2.2.1 i j) _)
  test := by
    intro i j f hf
    obtain ⟨r, hr⟩ := coordNorm_max v f hf
    have hn : tester p (F i) (F j) r ≠ 0 := by
      intro h
      rw [← tester_apply p, h, comp_zero, map_zero, map_zero] at hr
      exact (coordNorm_pos v f hf).ne' hr
    refine ⟨tester p (F i) (F j) r, coordNorm_pos v _ hn, ?_⟩
    rw [tester_apply, ← hr, mul_comm]
    exact mul_le_mul_left ((bounds v p F).choose_spec.2.2.2 i j r) _

section Tensor

variable (split : ∀ i j, BlockFrame F (F i ⊗ F j))

/-- Tensor two block morphisms and read a specified entry of the resulting matrix. -/
def tensorEntry (i j l m : I) (r : Fin (split i l).size) (u : Fin (split j m).size) :
    (F i ⟶ F j) →ₗ[k] (F l ⟶ F m) →ₗ[k]
      (F ((split i l).label r) ⟶ F ((split j m).label u)) :=
  (tensorHomLinear₂ k (F i) (F j) (F l) (F m)).compr₂
    ((Linear.leftComp k _ ((split i l).ι r)).comp
      (Linear.rightComp k _ ((split j m).π u)))

/-- Every fixed system of tensor decompositions has a finite table bound,
uniform in the labels and in the chosen matrix entry. -/
theorem ofFinite_tensor_le (F : I → C) (p : PivotalStructure C) (v : AbsoluteValue k ℝ≥0)
    (hv : IsNonarchimedean v) (split : ∀ i j, BlockFrame F (F i ⊗ F j)) :
    ∃ R : ℝ≥0, ∀ {i j l m : I} (x : F i ⟶ F j) (y : F l ⟶ F m) r u,
      (ofFinite F p v hv).q ((split i l).entry (split j m) (x ⊗ₘ y) r u) ≤
        R * ((ofFinite F p v hv).q x * (ofFinite F p v hv).q y) := by
  let S := Σ ij : I × I, Fin (split ij.1 ij.2).size
  obtain ⟨R, hR⟩ := Finite.exists_le fun t : S × S =>
    table (coordNorm v) (tensorEntry F split t.1.1.1 t.2.1.1 t.1.1.2 t.2.1.2 t.1.2 t.2.2)
  refine ⟨R, ?_⟩
  intro i j l m x y r u
  exact (bilinear_le v (coordNorm v) (coordNorm_zero v) (coordNorm_add v hv)
    (coordNorm_smul v) (tensorEntry F split i j l m r u) x y).trans
    (mul_le_mul_left (hR (⟨(i, l), r⟩, ⟨(j, m), u⟩)) _)

end Tensor

end CatLib.Frobenius.BlockNorm
