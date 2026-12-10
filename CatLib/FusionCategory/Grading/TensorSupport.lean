module

public import CatLib.CategoryTheory.Semisimple.SupportedObjects
public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.FusionCategory.FusionTensorPowers
public import CatLib.CategoryTheory.Monoidal.SumOfUnits

/-! # Tensor Serre subcategories and simple support

In a semisimple category the simple constituents determine membership in
any full subcategory closed under subquotients and finite sums. In a fusion
category this identifies a tensor Serre subcategory with a closed set of
simple labels. See EGNO, *Tensor Categories*, §§4.11 and 4.14.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical ZeroObject
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts

section Abelian
variable {C : Type*} [Category* C] [Abelian C] (S : Set (SimpleClass C))

/-- Supporting all simple subobjects on `S` is closed under extensions. -/
instance simpleSupport.extensions : (simpleSupport S).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {t} ht hx hz i := by
    rintro ⟨f,hf⟩
    by_cases h : f ≫ t.g = 0
    · let := ht.mono_f
      obtain ⟨g,hg⟩ := ht.exact.lift' f h
      exact hx i ⟨g, fun e => hf (by rw [← hg, e, zero_comp])⟩
    · exact hz i ⟨_,h⟩

/-- If simples are projective, support on `S` is a Serre condition. -/
instance simpleSupport.serre [∀ i : SimpleClass C, Projective i.rep] :
    (simpleSupport S).IsSerreClass where

theorem simpleSupport.biproduct {n : ℕ} (V : Fin n → C)
    (h : ∀ i, simpleSupport S (V i)) : simpleSupport S (⨁ V) := by
  rintro i ⟨f,hf⟩
  by_contra hn
  apply hf
  apply CategoryTheory.Limits.biproduct.hom_ext
  intro j
  rw [zero_comp]
  exact not_ne_iff.mp fun hne => hn (h j i ⟨_,hne⟩)

end Abelian

section Tensor
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
    {P : ObjectProperty C} (hp : IsTensorSubcategory P)
include hp

theorem IsTensorSubcategory.of_mono {X Y : C} (f : X ⟶ Y) [Mono f] (h : P Y) : P X :=
  hp.subquotient ⟨X, f, 𝟙 X, inferInstance, inferInstance⟩ h

theorem IsTensorSubcategory.of_iso {X Y : C} (e : X ≅ Y) (h : P X) : P Y :=
  hp.of_mono e.inv h

end Tensor

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
set_option backward.isDefEq.respectTransparency false

include k in
/-- Membership in a tensor subcategory is detected on `Hom(i,X) ≠ 0` for simple `i`. -/
theorem IsTensorSubcategory.iff_support {P : ObjectProperty C}
    (hp : IsTensorSubcategory P) (X : C) :
    P X ↔ simpleSupport {i : SimpleClass C | P i.rep} X := by
  constructor
  · rintro h i ⟨f,hf⟩
    let := mono_of_nonzero_from_simple hf
    exact hp.of_mono f h
  · intro h
    obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k X
    exact hp.of_iso e.symm (hp.sum _ (simpleSupport.mem_of_decomposition _ h v e))

include k in
/-- In a fusion category a tensor subcategory already satisfies the Serre axioms. -/
theorem IsTensorSubcategory.serre {P : ObjectProperty C} (hp : IsTensorSubcategory P) :
    P.IsSerreClass := by
  let (i : SimpleClass C) := FusionCategory.projective k i.rep
  have e : P = simpleSupport {i : SimpleClass C | P i.rep} :=
    funext fun X => propext (hp.iff_support k X)
  rw [e]
  infer_instance

variable [IsAlgClosed k] [Fintype (SimpleClass C)]

/-- The full subcategory specified by a closed set of labels is closed under
all tensor, subquotient, sum and duality operations. -/
theorem ClosedSimpleClasses.isTensor (S : ClosedSimpleClasses k C) :
    IsTensorSubcategory S.property := by
  apply isTensorSubcategory_of_subquotients_tensor k
  · let := FusionCategory.simpleUnit (C := C) k
    exact ⟨𝟙_ C, S.property.prop_unit, fun h => id_nonzero _ (h.eq_of_src _ _)⟩
  · exact simpleSupport.biproduct S.mem
  · rintro X Y ⟨Z,i,p,hi,hp⟩ h
    exact S.property.prop_of_epi p (S.property.prop_of_mono i h)
  · exact fun hx hy => ObjectProperty.prop_tensor hx hy

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- The trivial support consists exactly of sums `𝟙 ⊞ ⋯ ⊞ 𝟙`, including zero. -/
theorem simpleSupport_unit_iff (X : C) :
    simpleSupport {fusionUnitClass k} X ↔ IsSumOfTensorUnits X := by
  constructor
  · intro h
    obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition k X
    have hi (i : Fin n) : v i = fusionUnitClass k := simpleSupport.mem_of_decomposition _ h v e i
    exact ⟨n, ⟨e ≪≫ biproduct.mapIso (fun i => eqToIso (congrArg SimpleClass.rep (hi i)) ≪≫
      fusionUnitClassRepIso k)⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    apply (simpleSupport {fusionUnitClass k}).prop_of_mono e.hom
    apply simpleSupport.biproduct
    intro i
    apply (simpleSupport {fusionUnitClass k}).prop_of_mono (fusionUnitClassRepIso k).inv
    exact (simpleSupport.rep_iff _ _).mpr rfl

end CatLib
