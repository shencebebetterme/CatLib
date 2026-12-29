/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 11:12:11 +08:00
-/
module

public import CatLib.FusionRing.FibonacciAction
public import CatLib.FusionCategory.Finiteness.ModuleTables
public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.Dimension.FPCharacter
public import CatLib.FusionCategory.Dimension.ComplementaryRetracts
public import CatLib.TensorCategory.Module.DualExactAction

/-! # Fibonacci objects and the parity of a module category

A self-dual simple of dimension `φ` in a fusion category with no nontrivial
invertible simples has tensor square `𝟙 ⊞ X`. On every finite semisimple
module category such an object pairs the simples and forces even rank.
See *The Morita class of the Fibonacci Hecke category of type A3*, sections 3, 6 and 10.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped Classical MonoidalLeftAction goldenRatio
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]

/-- The nonnegative dimension character takes the golden value on
an object satisfying the Fibonacci square equation. -/
theorem fibonacci_fpDim {X : C}
    (sq : fusionFPDim k X ^ 2 = 1 + fusionFPDim k X) : fusionFPDim k X = φ := by
  have pos : 0 ≤ fusionFPDim k X := by
    by_cases z : IsZero X
    · exact (fusionFPDim_of_isZero k z).ge
    exact (fusionFPDim_pos_of_nonzero k _ z).le
  nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

/-- If every constituent of `X` has dimension at least `a`, a positive
dimension below `2 * a` forces the decomposition to have just one term. -/
theorem simple_of_fusionFPDim_lt_twice {X : C} {a : ℝ} (pos : 0 < fusionFPDim k X)
    (lt : fusionFPDim k X < 2 * a)
    (bound : ∀ i : SimpleClass C, (∃ f : i.rep ⟶ X, f ≠ 0) → a ≤ fusionFPDim k i.rep) :
    Simple X := by
  obtain ⟨n, v, ⟨e⟩⟩ := FusionCenter.exists_rep_decomposition k X
  let V := fun j => (v j).rep
  have h (j : Fin n) : a ≤ fusionFPDim k (v j).rep := by
    refine bound (v j) ⟨biproduct.ι V j ≫ e.inv, fun z => id_nonzero (v j).rep ?_⟩
    simpa [V] using congrArg (fun f => f ≫ e.hom ≫ biproduct.π V j) z
  have ge : (n : ℝ) * a ≤ fusionFPDim k X := by
    rw [fusionFPDim_of_decomposition k e]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  have small : n < 2 := by
    have ap : 0 < a := by linarith
    exact_mod_cast (lt_of_mul_lt_mul_right (ge.trans_lt lt) ap.le : (n : ℝ) < 2)
  have nz : n ≠ 0 := by
    rintro rfl
    rw [fusionFPDim_of_decomposition k e] at pos
    simp at pos
  obtain rfl : n = 1 := by omega
  exact Simple.of_iso (e ≪≫ biproductUniqueIso _)

/-- Below dimension two, a nonzero object cannot have a proper nonzero summand. -/
theorem simple_of_fusionFPDim_lt_two {X : C} (pos : 0 < fusionFPDim k X)
    (lt : fusionFPDim k X < 2) : Simple X :=
  simple_of_fusionFPDim_lt_twice k (a := 1) pos (by simpa) fun i _ =>
    one_le_fusionFPDim_of_nonzero k i.rep (Simple.not_isZero _)

omit [IsAlgClosed k] in
include k in
private theorem iso_of_unit_in_tensor {X Y : C} [Simple X] [Simple Y] (sd : Xᘁ ≅ X)
    {g : 𝟙_ C ⟶ X ⊗ Y} (gn : g ≠ 0) : Nonempty (X ≅ Y) := by
  let u := (ρ_ (Xᘁ : C)) ≪≫ sd
  let adj := tensorLeftHomLinearEquiv k (𝟙_ C) X (Xᘁ) Y
  let w : X ⟶ Y := u.inv ≫ adj.symm g
  have wn : w ≠ 0 := by
    intro z
    apply (map_ne_zero_iff _ adj.symm.injective).mpr gn
    simpa [w] using congrArg (fun f => u.hom ≫ f) z
  let : IsIso w := isIso_of_hom_simple wn
  exact ⟨asIso w⟩

/-- Under the dimension gap of Theorem 3.1, two distinct simples of
dimension `φ` have simple product of dimension `φ²` if the first is self-dual. -/
theorem simple_tensor_goldenRatio {X Y : C} [Simple X] [Simple Y] (sd : Xᘁ ≅ X)
    (ne : ¬ Nonempty (X ≅ Y)) (dx : fusionFPDim k X = φ) (dy : fusionFPDim k Y = φ)
    (gap : ∀ i : SimpleClass C, i ≠ fusionUnitClass k → φ ≤ fusionFPDim k i.rep) :
    Simple (X ⊗ Y) ∧ fusionFPDim k (X ⊗ Y) = φ ^ 2 := by
  have eq : fusionFPDim k (X ⊗ Y) = φ ^ 2 := by rw [fusionFPDim_tensor, dx, dy, sq]
  refine ⟨simple_of_fusionFPDim_lt_twice k (a := φ) ?_ ?_ ?_, eq⟩
  · rw [eq]
    exact sq_pos_of_pos Real.goldenRatio_pos
  · rw [eq, Real.goldenRatio_sq]
    linarith [Real.one_lt_goldenRatio]
  rintro i ⟨f,hf⟩
  refine gap i (fun hi => ne ?_)
  subst i
  let u : (fusionUnitClass (C := C) k).rep ≅ 𝟙_ C := fusionUnitClassRepIso k
  apply iso_of_unit_in_tensor k sd (g := u.inv ≫ f)
  exact fun z => hf (by simpa using congrArg (fun g => u.hom ≫ g) z)

omit [IsAlgClosed k] in
include k in
private theorem split_simple_mono {J A : C} [Simple J] {f : J ⟶ A} (nz : f ≠ 0) :
    ∃ Y, Nonempty (A ≅ J ⊞ Y) := by
  let : Mono f := mono_of_nonzero_from_simple nz
  let := FusionCategory.projective k J
  let := injective_of_projective J
  let r : A ⟶ J := Injective.factorThru (𝟙 J) f
  have ret : f ≫ r = 𝟙 J := Injective.comp_factorThru _ _
  let s := ShortComplex.Splitting.ofExactOfRetraction (ShortComplex.cokernelSequence f)
    (ShortComplex.cokernelSequence_exact f) r ret (inferInstanceAs (Epi (cokernel.π f)))
  exact ⟨cokernel f, ⟨s.isoBinaryBiproduct⟩⟩

private theorem biprod_dimension {A X Y : C} (e : A ≅ X ⊞ Y) :
    fusionFPDim k A = fusionFPDim k X + fusionFPDim k Y := by
  let := SimpleClass.fintype k C
  exact (fusionFPDim_iso k e).trans
    (fusionFPDim_bicone k (BinaryBiproduct.bicone X Y) biprod.total)

omit [IsAlgClosed k] in
private theorem complement_nonzero {A X Y : C} (e : A ≅ X ⊞ Y) [Simple Y] :
    e.hom ≫ biprod.snd ≠ 0 := by
  intro z
  apply id_nonzero Y
  simpa using congrArg (fun f => (biprod.inr ≫ e.inv) ≫ f) z

open GrothendieckRing in
/-- The adjoint square of any golden simple consists of the unit and a
Fibonacci generator. No assumption on the group of invertibles is needed. -/
theorem golden_adjoint (i : SimpleClass C) (dim : fusionFPDim k i.rep = φ) :
    ∃ j : SimpleClass C, fusionFPDim k j.rep = φ ∧
      GrothendieckRing.of (i.rep ⊗ (i.repᘁ : C)) = 1 + GrothendieckRing.of j.rep ∧
      GrothendieckRing.of (j.rep ⊗ j.rep) = 1 + GrothendieckRing.of j.rep := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let X := i.rep
  let := simple_rightDual k X
  let adj (A B : C) := tensorLeftHomLinearEquiv k A X (Xᘁ) B
  have un : (adj (𝟙_ C) (Xᘁ : C)) (ρ_ _).hom ≠ 0 := by
    rw [map_ne_zero_iff _ (adj _ _).injective]
    exact fun z => id_nonzero (Xᘁ : C) (by simpa [z] using (ρ_ (Xᘁ : C)).inv_hom_id.symm)
  obtain ⟨Y,⟨e⟩⟩ := split_simple_mono k un
  have dx : fusionFPDim k X = φ := dim
  have dd : fusionFPDim k (Xᘁ : C) = φ := (fusionFPDim_dual_rep k i).trans dim
  have dy : fusionFPDim k Y = φ := by
    have eq := biprod_dimension k e
    rw [fusionFPDim_tensor,dx,dd,fusionFPDim_unit] at eq
    nlinarith [Real.goldenRatio_sq]
  let : Simple Y := simple_of_fusionFPDim_lt_two k
    (dy.symm ▸ Real.goldenRatio_pos) (dy.symm ▸ Real.goldenRatio_lt_two)
  let p := (adj Y (Xᘁ : C)).symm (biprod.inr ≫ e.inv)
  have pn : p ≠ 0 := by
    apply (map_ne_zero_iff _ (adj _ _).symm.injective).mpr
    intro z
    apply id_nonzero Y
    simpa using congrArg (fun f => f ≫ e.hom ≫ biprod.snd) z
  let := epi_of_nonzero_to_simple pn
  let := FusionCategory.projective k (Xᘁ : C)
  have xn : Projective.factorThru (𝟙 (Xᘁ : C)) p ≠ 0 := by
    intro z
    have h := Projective.factorThru_comp (𝟙 (Xᘁ : C)) p
    rw [z,zero_comp] at h
    exact id_nonzero _ h.symm
  obtain ⟨Z,⟨r⟩⟩ := split_simple_mono k xn
  have dz : fusionFPDim k Z = 1 := by
    have eq := biprod_dimension k r
    rw [fusionFPDim_tensor,dd,dy] at eq
    nlinarith [Real.goldenRatio_sq]
  let : Simple Z := simple_of_fusionFPDim_lt_two k (by rw [dz];norm_num) (by rw [dz];norm_num)
  let : Simple (X ⊗ Z) := simple_of_fusionFPDim_lt_two k
    (by rw [fusionFPDim_tensor,dx,dz, mul_one];exact Real.goldenRatio_pos)
    (by rw [fusionFPDim_tensor,dx,dz,mul_one];exact Real.goldenRatio_lt_two)
  let g := adj Y Z (r.hom ≫ biprod.snd)
  have gn : g ≠ 0 := (map_ne_zero_iff _ (adj Y Z).injective).mpr (complement_nonzero k r)
  let := isIso_of_hom_simple gn
  have ex : of X * of (Xᘁ : C) = 1 + of Y := by
    rw [← of_tensor,of_iso e,← of_unit (C := C)]
    exact of_shortExact _ (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact
  have ey : of (Xᘁ : C) * of Y = of (Xᘁ : C) + of Z := by
    rw [← of_tensor,of_iso r]
    exact of_shortExact _ (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact
  have ez : of X * of Z = of Y := by rw [← of_tensor];exact of_iso (asIso g).symm
  refine ⟨SimpleClass.of Y,(fusionFPDim_iso k (SimpleClass.repOfIso Y)).trans dy,?_,?_⟩
  · rw [of_iso (SimpleClass.repOfIso Y),of_tensor];exact ex
  rw [of_tensor,of_iso (SimpleClass.repOfIso Y)]
  have h := congrArg (of X * ·) ey
  rw [← mul_assoc,ex,mul_add,ex,ez,add_mul,one_mul] at h
  exact add_left_cancel (h.trans (add_comm _ _))

/-- A self-dual simple of dimension `φ` obeys the Fibonacci fusion rule
when the tensor unit is the only invertible simple. -/
theorem fibonacci_tensor_square {X : C} [Simple X] (sd : Xᘁ ≅ X)
    (dim : fusionFPDim k X = φ)
    (units : ∀ i : SimpleClass C, IsTensorInvertible i.rep → i = fusionUnitClass k) :
    Nonempty (X ⊗ X ≅ (𝟙_ C) ⊞ X) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let adj (A B : C) := tensorLeftHomLinearEquiv k A X (Xᘁ) B
  let u := (ρ_ (Xᘁ : C)) ≪≫ sd
  have un : (adj (𝟙_ C) X) u.hom ≠ 0 := by
    rw [map_ne_zero_iff _ (adj _ _).injective]
    exact fun z => id_nonzero X (by simpa [z] using u.inv_hom_id.symm)
  obtain ⟨Y,⟨e⟩⟩ := split_simple_mono k un
  have dy : fusionFPDim k Y = φ := by
    have eq := biprod_dimension k e
    rw [fusionFPDim_tensor, dim, fusionFPDim_unit] at eq
    nlinarith [Real.goldenRatio_sq]
  let : Simple Y := simple_of_fusionFPDim_lt_two k
    (dy.symm ▸ Real.goldenRatio_pos) (dy.symm ▸ Real.goldenRatio_lt_two)
  let p := whiskerRightIso sd X
  have xn : (adj X Y) (p.hom ≫ e.hom ≫ biprod.snd) ≠ 0 := by
    rw [map_ne_zero_iff _ (adj _ _).injective]
    intro z
    apply complement_nonzero k e
    simpa using congrArg (fun f => p.inv ≫ f) z
  obtain ⟨Z,⟨r⟩⟩ := split_simple_mono k xn
  have dz : fusionFPDim k Z = 1 := by
    have eq := biprod_dimension k r
    rw [fusionFPDim_tensor, dim, dy] at eq
    nlinarith [Real.goldenRatio_sq]
  let : Simple Z := simple_of_fusionFPDim_lt_two k (by rw [dz]; norm_num) (by rw [dz]; norm_num)
  have unit : SimpleClass.of Z = fusionUnitClass k := units _ <|
    tensorInvertible_of_fusionFPDim_sq k _ (by
      rw [fusionFPDim_iso k (SimpleClass.repOfIso Z), dz, one_pow])
  let v : Z ≅ 𝟙_ C := (SimpleClass.repOfIso Z).symm ≪≫
    eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso k
  let g : 𝟙_ C ⟶ X ⊗ Y := v.inv ≫ biprod.inr ≫ r.inv
  have gn : g ≠ 0 := by
    intro z
    apply id_nonzero Z
    simpa [g] using congrArg (fun f => v.hom ≫ f ≫ r.hom ≫ biprod.snd) z
  obtain ⟨w⟩ := iso_of_unit_in_tensor k sd gn
  exact ⟨e ≪≫ biprod.mapIso (Iso.refl _) w.symm⟩

section Module
variable {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [Fintype (SimpleClass M)] (ss : ∀ m : M, IsFiniteSemisimple m)

include ss in
/-- The action of a self-dual object with `X ⊗ X ≅ 𝟙 ⊞ X` is a symmetric
integral Fibonacci operator on the actual module simples. -/
theorem moduleActionMatrix_isFibonacci {X : C} (sd : Xᘁ ≅ X)
    (sq : X ⊗ X ≅ (𝟙_ C) ⊞ X) :
    IsFibonacciAction (moduleActionMatrix (M := M) k X) where
  nonneg _ _ := Int.natCast_nonneg _
  symm i j := by
    have eq : moduleActionMatrix (M := M) k (Xᘁ) = moduleActionMatrix (M := M) k X := by
      ext t s
      exact congrArg Nat.cast
        (Linear.homCongr k (Iso.refl t.rep) ((actionRight C s.rep).mapIso sd)).finrank_eq
    rw [moduleActionMatrix_rightDual k ss] at eq
    exact congrArg (fun A => A j i) eq
  quadratic := by
    rw [← moduleActionMatrix_tensor k ss, ← moduleActionMatrix_unit (C := C) k]
    ext t s
    let F := actionRight C s.rep
    let : F.Additive := Functor.additive_of_preserves_binary_products _
    let b := BinaryBiproduct.bicone (𝟙_ C) X
    have eq := ((Linear.homCongr k (Iso.refl t.rep) (F.mapIso sq)).trans
      (homToBiconeEquiv k _ (mapBicone_total b biprod.total F) t.rep)).finrank_eq
    rw [Module.finrank_prod] at eq
    simp only [Matrix.add_apply, moduleActionMatrix]
    exact (congrArg (Nat.cast : ℕ → ℤ) eq).trans (Nat.cast_add ..)

include ss in
/-- The presence of a Fibonacci object rules out odd rank even for a
decomposable semisimple module category. -/
theorem even_module_rank_of_fibonacci {X : C} (sd : Xᘁ ≅ X)
    (sq : X ⊗ X ≅ (𝟙_ C) ⊞ X) : Even (Fintype.card (SimpleClass M)) :=
  (moduleActionMatrix_isFibonacci k ss sd sq).even_card

include ss in
/-- A module FP dimension vector is a common left eigenvector of action
matrices, with eigenvalue `FPdim(X)` for `N(X)`. -/
theorem IsModuleFPDimension.actionMatrix {d : M → ℝ}
    (hd : IsModuleFPDimension (C := C) k d) (X : C) (i : SimpleClass M) :
    ∑ j : SimpleClass M, (moduleActionMatrix k X j i : ℝ) * d j.rep =
      fusionFPDim k X * d i.rep := by
  obtain ⟨n,v,⟨e⟩⟩ := (ss (X ⊙ₗ i.rep)).exists_rep_decomposition
  rw [← hd.action, hd.sum e]
  have h (j : SimpleClass M) : Module.finrank k (j.rep ⟶ X ⊙ₗ i.rep) =
      ∑ a, if j = v a then 1 else 0 := by
    simpa only [Functor.id_obj, simpleClass_hom_finrank] using
      hom_finrank_map_of_decomposition k e (𝟭 M) j.rep
  simp only [moduleActionMatrix, h, Nat.cast_sum, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

include ss in
/-- At an unlooped module simple, the matched neighbor has dimension
exactly `φ` times its dimension. -/
theorem IsModuleFPDimension.fibonacci_partner {d : M → ℝ}
    (hd : IsModuleFPDimension (C := C) k d) {X : C} (sd : Xᘁ ≅ X)
    (sq : X ⊗ X ≅ (𝟙_ C) ⊞ X) {i : SimpleClass M}
    (noLoop : moduleActionMatrix k X i i = 0) :
    d ((moduleActionMatrix_isFibonacci k ss sd sq).partner i).rep = φ * d i.rep := by
  let h := moduleActionMatrix_isFibonacci k ss sd sq
  have fp : fusionFPDim k X = φ := by
    apply fibonacci_fpDim
    have eq := biprod_dimension k sq
    rw [fusionFPDim_tensor, fusionFPDim_unit] at eq
    exact (pow_two _).trans eq
  apply h.partner_weight (d := fun j => d j.rep) _ noLoop
  intro j
  simp_rw [h.symm j]
  rw [← fp]
  exact hd.actionMatrix k ss X j

end Module

/-- A self-dual simple of golden dimension forces even rank if the unit
is the only invertible. This excludes the odd rank case of Proposition 10.1. -/
theorem even_rank_of_goldenRatio [Fintype (SimpleClass C)] {X : C} [Simple X]
    (sd : Xᘁ ≅ X) (dim : fusionFPDim k X = φ)
    (units : ∀ i : SimpleClass C, IsTensorInvertible i.rep → i = fusionUnitClass k) :
    Even (Fintype.card (SimpleClass C)) := by
  let := regularLinearModuleCategory (C := C) k
  obtain ⟨sq⟩ := fibonacci_tensor_square k sd dim units
  exact even_module_rank_of_fibonacci k
    (IsMultifusionCategory.semisimple (C := C) (k := k)) sd sq

end CatLib
