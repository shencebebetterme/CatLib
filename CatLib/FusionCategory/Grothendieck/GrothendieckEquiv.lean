/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.FusionCategory.Grothendieck.FusionDuality
public import CatLib.TensorCategory.TensorStructure
public import CatLib.TensorCategory.FiniteTensor

/-! # The Grothendieck ring as the regular fusion matrix algebra -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical

namespace CatLib

universe w u v

section

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
variable [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

attribute [local instance] Abelian.hasFiniteBiproducts

include k in
/-- Every object of a fusion category is projective, since it is a finite sum of
projective simples. In particular all its short exact sequences split. -/
theorem FusionCategory.projective (X : C) : Projective X := by
  let := MultifusionCategory.ofExisting k C
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  let (i : Fin n) : Simple (V i) := hV i
  let (i : Fin n) : Projective (V i) := MultifusionCategory.projective_simple k (V i)
  apply Projective.of_iso e.symm
  constructor
  intro Y Z f g epi
  refine ⟨biproduct.desc (fun i ↦ Projective.factorThru (biproduct.ι V i ≫ f) g), ?_⟩
  ext i
  simp

/-- Applying Hom from `Z` to a short exact sequence in a fusion category adds the
dimensions of the outer terms. The splitting identifies the middle Hom with their product. -/
theorem fusion_hom_finrank_shortExact (Z : C) (S : ShortComplex C) (h : S.ShortExact) :
    Module.finrank k (Z ⟶ S.X₂) = Module.finrank k (Z ⟶ S.X₁) + Module.finrank k (Z ⟶ S.X₃) := by
  let := FusionCategory.projective k S.X₃
  let e := h.splittingOfProjective.isoBinaryBiproduct
  let b : (Z ⟶ S.X₁ ⊞ S.X₃) ≃ₗ[k] (Z ⟶ S.X₁) × (Z ⟶ S.X₃) :=
    { toFun := fun f ↦ (f ≫ biprod.fst, f ≫ biprod.snd)
      invFun := fun x ↦ biprod.lift x.1 x.2
      left_inv := fun f ↦ by ext <;> simp
      right_inv := fun x ↦ by simp
      map_add' := fun f g ↦ by simp
      map_smul' := fun r f ↦ by simp }
  exact ((Linear.homCongr k (Iso.refl Z) e).trans b).finrank_eq.trans (Module.finrank_prod ..)

variable [IsAlgClosed k] [Fintype (SimpleClass C)]

/-- The class of `X` in the matrix algebra has the multiplicities of its simple
summands as coefficients in the distinguished integral basis. -/
def fusionObjectClass (X : C) : fusionMatrixAlgebra (C := C) k :=
  ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ X) : ℤ) • fusionClassBasis k i

/-- The regular action of an actual object is precisely its (integral) fusion matrix. -/
@[simp] theorem fusionObjectClass_val (X : C) :
    ((fusionObjectClass k X : fusionMatrixAlgebra k) : Matrix _ _ ℤ) =
      (Nat.castRingHom ℤ).mapMatrix (fusionMatrix k X) := by
  let A := fusionMatrixAlgebra (C := C) k
  change A.val (∑ i : SimpleClass C, _ • fusionClassBasis k i) = _
  rw [map_sum]
  simp only [map_zsmul]
  ext i j
  rw [Matrix.sum_apply]
  have entries (l : SimpleClass C) : A.val (fusionClassBasis k l) i j =
      (Module.finrank k (i.rep ⟶ l.rep ⊗ j.rep) : ℤ) := by
    change ((fusionClassBasis k l : fusionMatrixAlgebra k) : Matrix _ _ ℤ) i j = _
    rw [fusionClassBasis_val]
    rfl
  simp only [Matrix.smul_apply, entries, zsmul_eq_mul]
  change ∑ l : SimpleClass C, (Module.finrank k (l.rep ⟶ X) : ℤ) *
    (Module.finrank k (i.rep ⟶ (tensorRight j.rep).obj l.rep) : ℤ) =
      (Module.finrank k (i.rep ⟶ (tensorRight j.rep).obj X) : ℤ)
  exact_mod_cast (hom_finrank_map_eq_sum_simples k (tensorRight j.rep) i.rep X).symm

/-- The simple representative of `i` gives the corresponding basis vector. -/
@[simp] theorem fusionObjectClass_rep (i : SimpleClass C) :
    fusionObjectClass k i.rep = fusionClassBasis k i := by
  apply Subtype.ext
  rw [fusionObjectClass_val, fusionClassBasis_val]
  rfl

/-- Isomorphic objects have the same multiplicities of every simple class. -/
theorem fusionObjectClass_iso {X Y : C} (e : X ≅ Y) :
    fusionObjectClass k X = fusionObjectClass k Y := by
  apply Finset.sum_congr rfl
  intro i _
  rw [(Linear.homCongr k (Iso.refl i.rep) e).finrank_eq]

/-- Exact additivity of the multiplicity vector. -/
theorem fusionObjectClass_shortExact (S : ShortComplex C) (h : S.ShortExact) :
    fusionObjectClass k S.X₂ = fusionObjectClass k S.X₁ + fusionObjectClass k S.X₃ := by
  simp only [fusionObjectClass, fusion_hom_finrank_shortExact k _ S h, Nat.cast_add,
    add_smul, Finset.sum_add_distrib]

/-- Characteristic classes multiply under tensor product in the given order. -/
theorem fusionObjectClass_tensor (X Y : C) :
    fusionObjectClass k (X ⊗ Y) = fusionObjectClass k X * fusionObjectClass k Y := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, fusionObjectClass_val, fusionMatrix_tensor, map_mul]

/-- The short-exact-sequence presentation acts on the simple classes by the usual
fusion matrices. This homomorphism sends every simple to its distinguished basis vector. -/
def GrothendieckRing.toFusionAlgebra : GrothendieckRing C →+* fusionMatrixAlgebra (C := C) k :=
  lift (fusionObjectClass k) (fusionObjectClass_iso k) (fusionObjectClass_shortExact k)
    (fusionObjectClass_tensor k) (by
      rw [← fusionObjectClass_iso k (fusionUnitClassRepIso (C := C) k), fusionObjectClass_rep,
        fusionClassBasis_unit])

/-- The linear inverse sends the simple basis vector `i` back to the class of `i.rep`. -/
def fusionClassToGrothendieck : fusionMatrixAlgebra (C := C) k →ₗ[ℤ] GrothendieckRing C :=
  (fusionClassBasis k).constr ℤ (fun i ↦ GrothendieckRing.of i.rep)

/-- On a distinguished basis vector the linear inverse returns its object-generator. -/
@[simp] theorem fusionClassToGrothendieck_basis (i : SimpleClass C) :
    fusionClassToGrothendieck k (fusionClassBasis k i) = GrothendieckRing.of i.rep := by
  simp [fusionClassToGrothendieck]

/-- In the exact-sequence presentation the class of an object is the integral sum
of its simple classes with their Hom multiplicities. The proof strips off one simple
quotient of a composition series at a time. -/
theorem GrothendieckRing.of_eq_sum_simples (X : C) :
    of X = ∑ i : SimpleClass C, (Module.finrank k (i.rep ⟶ X) : ℤ) • of i.rep := by
  suffices h : fusionClassToGrothendieck k (fusionObjectClass k X) = of X by
    simpa only [fusionObjectClass, map_sum, map_smul, fusionClassToGrothendieck_basis] using h.symm
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  induction s with
  | @zero Z hX =>
    let S := ShortComplex.mk (0 : Z ⟶ Z) (0 : Z ⟶ Z) (by simp)
    have h := (ShortComplex.Splitting.ofIsZero S hX hX hX).shortExact
    have ho : of Z = 0 := by
      have z : of Z = of Z + of Z := of_shortExact S h
      exact add_eq_left.mp z.symm
    have hm : fusionObjectClass k Z = 0 := by
      have z : fusionObjectClass k Z = fusionObjectClass k Z + fusionObjectClass k Z :=
        fusionObjectClass_shortExact k S h
      exact add_eq_left.mp z.symm
    rw [hm, map_zero, ho]
  | snoc S h h₃ _ ih =>
    let := h₃
    rw [fusionObjectClass_shortExact k S h, map_add, ih, of_shortExact S h]
    congr 1
    let e := SimpleClass.repOfIso S.X₃
    rw [← fusionObjectClass_iso k e, fusionObjectClass_rep, fusionClassToGrothendieck_basis,
      of_iso e]

/-- An element of the matrix algebra is sent back to the same integral combination of
simple object classes in the exact-sequence presentation. -/
def fusionAlgebraToGrothendieck : fusionMatrixAlgebra (C := C) k →+* GrothendieckRing C where
  __ := (fusionClassToGrothendieck k).toAddMonoidHom
  map_one' := by
    rw [← fusionClassBasis_unit (C := C) k]
    exact (fusionClassToGrothendieck_basis k _).trans ((GrothendieckRing.of_iso
      (fusionUnitClassRepIso (C := C) k)).trans GrothendieckRing.of_unit)
  map_mul' x y := by
    let L := fusionClassToGrothendieck (C := C) k
    let b := fusionClassBasis (C := C) k
    have hm (i j : SimpleClass C) : L (b i * b j) = L (b i) * L (b j) := by
      change fusionClassToGrothendieck k (fusionClassBasis k i * fusionClassBasis k j) = _
      rw [fusionClassBasis_mul, map_sum]
      simp only [map_smul, L, b, fusionClassToGrothendieck_basis]
      exact (GrothendieckRing.of_eq_sum_simples k (i.rep ⊗ j.rep)).symm.trans
        (GrothendieckRing.of_tensor i.rep j.rep)
    change L (x * y) = L x * L y
    calc
      _ = L ((∑ i, b.repr x i • b i) * (∑ j, b.repr y j • b j)) := by rw [b.sum_repr, b.sum_repr]
      _ = (∑ i, b.repr x i • L (b i)) * (∑ j, b.repr y j • L (b j)) := by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, hm]
      _ = _ := by simp_rw [← map_smul, ← map_sum, b.sum_repr]

end

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [FusionCategory k C]
/-- The distinguished simple isomorphism class of the tensor unit. -/
abbrev FusionCategory.unitClass : SimpleClass C :=
  fusionUnitClass (C := C) k

variable [IsAlgClosed k] [Fintype (SimpleClass C)]

/-- For a fusion category over an algebraically closed field the universal Grothendieck ring
is the regular fusion matrix algebra. Its basis corresponds exactly to the simple classes. -/
def grothendieckFusionEquiv : GrothendieckRing C ≃+* fusionMatrixAlgebra (C := C) k :=
  RingEquiv.ofRingHom (GrothendieckRing.toFusionAlgebra k) (fusionAlgebraToGrothendieck k) (by
    apply RingHom.ext
    intro x
    change GrothendieckRing.toFusionAlgebra k (fusionClassToGrothendieck k x) = x
    let b := fusionClassBasis (C := C) k
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul, map_zsmul, b, fusionClassToGrothendieck_basis,
      GrothendieckRing.toFusionAlgebra, GrothendieckRing.lift_of, fusionObjectClass_rep]
    exact b.sum_repr x) (by
    apply RingQuot.ringQuot_ext
    apply FreeRing.hom_ext
    intro X
    change fusionClassToGrothendieck k (GrothendieckRing.toFusionAlgebra k (GrothendieckRing.of X)) =
      GrothendieckRing.of X
    simp only [GrothendieckRing.toFusionAlgebra, GrothendieckRing.lift_of, fusionObjectClass,
      map_sum, map_smul, fusionClassToGrothendieck_basis]
    exact (GrothendieckRing.of_eq_sum_simples k X).symm)

/-- The fusion matrix equivalence evaluates an object-generator by tensoring with that object. -/
@[simp] theorem grothendieckFusionEquiv_of (X : C) :
    grothendieckFusionEquiv k (GrothendieckRing.of X) = fusionObjectClass k X :=
  GrothendieckRing.lift_of ..

/-- A fusion category realizes the categorification of its own integral based ring in
the sense of EGNO 4.10.1. The labels are its intrinsic simple isomorphism classes. -/
def fusionCategorification : Categorification (fusionBasedRingData (C := C) k) k C where
  ringEquiv := (grothendieckFusionEquiv k).symm
  indices := Equiv.refl _
  on_basis i := by
    apply (grothendieckFusionEquiv k).injective
    rw [RingEquiv.apply_symm_apply, grothendieckFusionEquiv_of]
    exact (fusionObjectClass_rep k i).symm

end CatLib
