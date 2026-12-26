/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:35:05 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.Factorization.PairWeight
public import CatLib.TensorCategory.Factorization.OrbitQuotient
public import CatLib.CategoryTheory.Abelian.HomLengthBound

/-! # Proportionality on the two-sided orbit of the tensor unit -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    [Fintype (SimpleClass A)] [Fintype (SimpleClass C)]
local notation "P" => SimpleProjectiveCovers.choose k A
local notation "Q" => SimpleProjectiveCovers.choose k C
local notation "w" => pairWeight (k := k) i j
variable (h : TwoSidedExact (k := k) i j)

section
omit [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [j.Additive] [j.Monoidal] [IsTensorFunctor k j]

theorem pairWeight_iso {X Y : B} (e : X ≅ Y) : w X = w Y := by
  simp only [pairWeight,(Linear.homCongr k (Iso.refl _) e).finrank_eq]

theorem pairWeight_nonneg (Z : B) : 0 ≤ w Z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (fpDim_of_nonzero k (Simple.not_isZero _)).le)
      (fpDim_of_nonzero k (Simple.not_isZero _)).le

theorem pairWeight_outside {Z : B} [Simple Z] (z : ¬ Orbit (k := k) i j Z) : w Z = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  have : Subsingleton (i.obj ((P).obj x) ⊗ j.obj ((Q).obj y) ⟶ Z) := by
    apply subsingleton_of_forall_eq 0
    intro f
    by_contra nf
    let := epi_of_nonzero_to_simple nf
    exact z ⟨_,_,_,𝟙 _,f,inferInstance,inferInstance⟩
  simp [Module.finrank_zero_of_subsingleton]

include h in
theorem TwoSidedExact.pairWeight_add (S : ShortComplex B) (hs : S.ShortExact) :
    w S.X₂ = w S.X₁ + w S.X₃ := by
  unfold pairWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  let := h.pair ((P).obj x) ((Q).obj y)
  rw [finrank_projectiveHom_shortExact k _ S hs,Nat.cast_add,add_mul,add_mul]

/-- The regular Hom weight is subadditive without any exactness
assumption on the action. -/
theorem pairWeight_subadditive (S : ShortComplex B) (hs : S.ShortExact) :
    w S.X₂ ≤ w S.X₁ + w S.X₃ := by
  unfold pairWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← add_mul,← add_mul,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (finrank_hom_shortExact_le k _ S hs))
    (fpDim_of_nonzero k (Simple.not_isZero _)).le)
    (fpDim_of_nonzero k (Simple.not_isZero _)).le

theorem pairWeight_bound (c : ℝ)
    (b : ∀ s : SimpleClass B, w s.rep ≤ c * fpDim k s.rep) (Z : B) :
    w Z ≤ c * fpDim k Z := by
  obtain ⟨t⟩ := LocallyFinite.finite_length (k := k) Z
  induction t with
  | @zero X z =>
    have (T : B) := (z.unique_from T).some
    simp [pairWeight,Module.finrank_zero_of_subsingleton,(fpDim_eq_zero_iff k X).mpr z]
  | snoc S hs s _ ih =>
    refine (pairWeight_subadditive S hs).trans ?_
    rw [fpDim_shortExact k S hs,mul_add]
    refine add_le_add ih ?_
    let e := SimpleClass.repOfIso S.X₃
    rw [← pairWeight_iso e,← fpDim_iso k e]
    exact b _

theorem pairWeight_subquotient_eq {c : ℝ} (b : ∀ Z : B, w Z ≤ c * fpDim k Z)
    {X Y : B} (f : IsSubquotientOf X Y) (e : w Y = c * fpDim k Y) :
    w X = c * fpDim k X := by
  have ends (S : ShortComplex B) (s : S.ShortExact) (eq : w S.X₂ = c * fpDim k S.X₂) :
      w S.X₁ = c * fpDim k S.X₁ ∧ w S.X₃ = c * fpDim k S.X₃ := by
    have le := pairWeight_subadditive (i:=i) (j:=j) (k:=k) S s
    rw [fpDim_shortExact k S s,mul_add] at eq
    constructor <;> linarith [b S.X₁,b S.X₃]
  obtain ⟨T,f,g,m,p⟩ := f
  have s := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f) m
    (inferInstanceAs (Epi (cokernel.π f)))
  have t := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact g)
    (inferInstanceAs (Mono (kernel.ι g))) p
  exact (ends _ t (ends _ s e).1).2

theorem TwoSidedExact.bound (_h : TwoSidedExact (k := k) i j) (c : ℝ)
    (b : ∀ s : SimpleClass B, w s.rep ≤ c * fpDim k s.rep) (Z : B) :
    w Z ≤ c * fpDim k Z :=
  pairWeight_bound c b Z

theorem TwoSidedExact.subquotient_eq (_h : TwoSidedExact (k := k) i j) {c : ℝ} (b : ∀ Z : B, w Z ≤ c * fpDim k Z)
    {X Y : B} (f : IsSubquotientOf X Y) (e : w Y = c * fpDim k Y) :
    w X = c * fpDim k X :=
  pairWeight_subquotient_eq b f e

end


omit [IsAlgClosed k] [Fintype (SimpleClass A)] [Fintype (SimpleClass C)]
  [i.Additive] [IsTensorFunctor k i] [j.Additive] [IsTensorFunctor k j] in
/-- The unit belongs to the two-sided orbit of each simple in its orbit. -/
private theorem return_of_quotient {Z : B} [Simple Z] {X : A} {Y : C}
    (p : i.obj X ⊗ j.obj Y ⟶ Z) [Epi p] :
    ∃ X Y, IsSubquotientOf (𝟙_ B) ((i.obj X ⊗ Z) ⊗ j.obj Y) := by
  let := RingCategory.simpleUnit (C := B) k
  let := mapExactPairing i (ᘁX) X
  let := mapExactPairing j Y (Yᘁ)
  let e := (tensorLeftHomLinearEquiv k (j.obj Y) (i.obj (ᘁX)) (i.obj X) Z).trans
    ((Linear.homCongr k (λ_ (j.obj Y)).symm (Iso.refl _)).trans
      (tensorRightHomLinearEquiv k (𝟙_ B) (j.obj Y) (j.obj (Yᘁ)) _))
  have n : e p ≠ 0 := fun t => Simple.not_isZero Z
    (IsZero.of_epi_eq_zero p ((map_eq_zero_iff e e.injective).mp t))
  let := mono_of_nonzero_from_simple n
  exact ⟨ᘁX,Yᘁ,_,e p,𝟙 _,inferInstance,inferInstance⟩

omit [IsAlgClosed k] [Fintype (SimpleClass A)] [Fintype (SimpleClass C)] in
include h in
/-- The unit belongs to the two-sided orbit of each simple in its orbit. -/
theorem TwoSidedExact.return_unit {Z : B} [Simple Z] (z : Orbit (k := k) i j Z) :
    ∃ X Y, IsSubquotientOf (𝟙_ B) ((i.obj X ⊗ Z) ⊗ j.obj Y) := by
  obtain ⟨X,Y,_,_,p,ep⟩ := h.quotient z
  exact return_of_quotient (k := k) p

/-- The two regular projectives have a common eigenvector on the orbit.
A maximizing simple transports equality to the unit and thence to the
whole orbit. No assumption on the intersection is required here. -/
theorem orbit_weight {Z : B} (z : Orbit (k := k) i j Z) :
    w Z = w (𝟙_ B) * fpDim k Z := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := B)
  let := Fintype.ofFinite (SimpleClass B)
  let := RingCategory.simpleUnit (C := B) k
  let R := Finset.univ.filter (fun s : SimpleClass B => Orbit (k := k) i j s.rep)
  have mem (s : SimpleClass B) : s ∈ R ↔ Orbit (k := k) i j s.rep := by simp [R]
  have ne : R.Nonempty := by
    let e := SimpleClass.repOfIso (𝟙_ B) ≪≫ (λ_ (𝟙_ B)).symm ≪≫
      tensorIso (Functor.Monoidal.εIso i) (Functor.Monoidal.εIso j)
    exact ⟨_,(mem _).mpr ⟨_,_,_,e.hom,𝟙 _,inferInstance,inferInstance⟩⟩
  obtain ⟨s,hs,r⟩ := R.exists_max_image (fun x => w x.rep / fpDim k x.rep) ne
  let c := w s.rep / fpDim k s.rep
  have pos (x : SimpleClass B) := fpDim_of_nonzero k (Simple.not_isZero x.rep)
  have b : ∀ x : SimpleClass B, w x.rep ≤ c * fpDim k x.rep := by
    intro x
    by_cases hx : x ∈ R
    · exact (div_le_iff₀ (pos x)).mp (r x hx)
    rw [pairWeight_outside ((mem x).not.mp hx)]
    exact mul_nonneg (div_nonneg (pairWeight_nonneg _) (pos s).le) (pos x).le
  have eq (X : A) (Y : C) {V : B} (v : w V = c * fpDim k V) :
      w ((i.obj X ⊗ V) ⊗ j.obj Y) = c * fpDim k ((i.obj X ⊗ V) ⊗ j.obj Y) := by
    rw [pairWeight_right,pairWeight_left,v,fpDim_tensor,fpDim_tensor,
      (IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
      (IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k]
    ring
  obtain ⟨X',Y',p,hp⟩ := orbit_quotient k i j ((mem _).mp hs)
  obtain ⟨X,Y,f⟩ := return_of_quotient (k := k) p
  have u := pairWeight_subquotient_eq (pairWeight_bound c b) f (eq X Y (div_mul_cancel₀ _ (pos s).ne').symm)
  obtain ⟨L,M,g⟩ := z
  have d := eq L M u
  let e := tensorIso (ρ_ (i.obj L)) (Iso.refl (j.obj M))
  rw [pairWeight_iso e,fpDim_iso k e] at d
  rw [fpDim_unit,mul_one] at u
  rw [u]
  exact pairWeight_subquotient_eq (pairWeight_bound c b) g d


theorem TwoSidedExact.orbit_weight (_h : TwoSidedExact (k := k) i j) {Z : B} (z : Orbit (k := k) i j Z) :
    w Z = w (𝟙_ B) * fpDim k Z :=
  FiniteFactorization.orbit_weight z

variable [Fintype (SimpleClass B)]

/-- FP dimension of the two-sided orbit of the unit, with each simple
weighted by its ambient projective cover. -/
def orbitDim (i : A ⥤ B) (j : C ⥤ B) : ℝ :=
  ∑ s : SimpleClass B with Orbit (k := k) i j s.rep,
    fpDim k s.rep * fpDim k ((SimpleProjectiveCovers.choose k B).obj s)

include h in
theorem TwoSidedExact.dimension_weight :
    globalFPDim k A * globalFPDim k C = orbitDim (k := k) i j * w (𝟙_ B) := by
  let D := SimpleProjectiveCovers.choose k B
  calc
    _ = ∑ s : SimpleClass B, w s.rep * fpDim k (D.obj s) := by
      rw [globalFPDim_eq_sum,globalFPDim_eq_sum,Finset.sum_mul]
      unfold pairWeight
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ (α := SimpleClass B))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum,Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      let U := i.obj ((P).obj x) ⊗ j.obj ((Q).obj y)
      let : Projective U := h.pair _ _
      have e : (∑ s : SimpleClass B, (Module.finrank k (U ⟶ s.rep) : ℝ) * fpDim k (D.obj s)) =
          fpDim k U := by
        simp only [fpDim_eq_dimensionCharacter]
        exact QuasiTensorStructure.projective_dimension k D U
      have d : fpDim k U = fpDim k ((P).obj x) * fpDim k ((Q).obj y) := by
        unfold U
        rw [fpDim_tensor,(IsTensorFunctor.toQuasiTensorStructure k i).finiteFPDim_map k,
          (IsTensorFunctor.toQuasiTensorStructure k j).finiteFPDim_map k]
      rw [show fpDim k x.rep * fpDim k ((P).obj x) * (fpDim k y.rep * fpDim k ((Q).obj y)) =
        fpDim k x.rep * fpDim k y.rep * fpDim k U by rw [d]; ring,← e,Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold U
      ring
    _ = _ := by
      rw [orbitDim,Finset.sum_mul,Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      split
      · rename_i z
        rw [h.orbit_weight z]
        unfold D
        ring
      · rename_i z
        rw [pairWeight_outside z,zero_mul]

end CatLib.FiniteFactorization
