/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:54:07 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Indicator
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport

/-! # Cosemisimple unimodularity and splitting the unit in the center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

/-- A retraction of a central map out of the unit can be chosen central
whenever a retraction exists in the underlying category. -/
def UnitLifting (C : Type*) [Category* C] [MonoidalCategory C] : Prop :=
  ∀ {Z : Center C} (i : 𝟙_ (Center C) ⟶ Z) (r : Z.1 ⟶ 𝟙_ C),
    i.f ≫ r = 𝟙 _ → ∃ t : Z ⟶ 𝟙_ (Center C), i ≫ t = 𝟙 _

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]

include F in
theorem unitLifting_reflect (h : UnitLifting D) : UnitLifting C := by
  intro Z i r hr
  let G := mapEquivalence F
  let e := Functor.Monoidal.εIso G
  obtain ⟨t,ht⟩ := h (e.hom ≫ G.map i) (F.map r ≫ e.inv.f) (by
    change (e.hom.f ≫ F.map i.f) ≫ _ = _
    rw [assoc,← assoc (F.map _),← F.map_comp,hr,F.map_id,id_comp]
    exact congrArg Center.Hom.f e.hom_inv_id)
  refine ⟨G.preimage (t ≫ e.hom), G.map_injective ?_⟩
  rw [G.map_comp,G.map_preimage,G.map_id]
  apply (cancel_epi e.hom).mp
  rw [← assoc,← assoc,ht,id_comp,comp_id]

include F in
theorem unitLifting_iff : UnitLifting C ↔ UnitLifting D := by
  let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  let := F.asEquivalence.inverseMonoidal
  exact ⟨unitLifting_reflect F.asEquivalence.inverse, unitLifting_reflect F⟩

end

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "U" => 𝟙_ (Center C)
local notation "η" => a.unit.app (𝟙_ (Center C))

/-- Definition 4.13, taking the distinguished object to be the unit
and the identity as the chosen isomorphism in (4.30). -/
def CU : Prop := IsUnimodularCategory C ∧
  ∃ l : I.obj (𝟙_ C) ⟶ U, (η).f ≫ l.f ≠ 0

include k in
theorem cu_iff : CU k a ↔ UnitLifting C := by
  let := RingCategory.simpleUnit (C := C) k
  let : Simple (𝟙_ (Center C)).fst := RingCategory.simpleUnit (C := C) k
  let : Simple ((𝟭 (Center C)).obj (𝟙_ (Center C))).fst := RingCategory.simpleUnit (C := C) k
  constructor
  · rintro ⟨_,l,nz⟩
    let b := (η) ≫ l
    have : IsIso b.f := (isIso_iff_nonzero b.f).mpr nz
    let e := Center.isoMk b
    intro Z i r hr
    refine ⟨(a.unit.app Z ≫ I.map r) ≫ l ≫ e.inv,?_⟩
    have eq : i ≫ a.unit.app Z ≫ I.map r = (η) := by
      rw [← assoc,show i ≫ a.unit.app Z = (η) ≫ I.map i.f from a.unit.naturality i,assoc]
      change _ ≫ I.map i.f ≫ I.map r = _
      rw [← I.map_comp,hr,I.map_id,comp_id]
    rw [← assoc,eq,← assoc]
    exact e.hom_inv_id
  · intro h
    obtain ⟨l,hl⟩ := h (η) (a.counit.app (𝟙_ C)) (a.left_triangle_components (U))
    have nz : (η).f ≫ l.f ≠ 0 := by
      rw [show (η).f ≫ l.f = 𝟙 _ from congrArg Center.Hom.f hl]
      exact id_nonzero _
    have ne : l ≠ 0 := by
      intro e
      apply nz
      rw [e]
      exact comp_zero
    obtain ⟨D,hd⟩ := exists_distinguishedObject k C
    obtain ⟨e⟩ := (modular_object k a hd (𝟙_ C)).mp ⟨l,ne⟩
    obtain ⟨s,P,p,q,hp,hq⟩ := hd
    let := hq.projective
    let := hq.epi
    exact ⟨⟨inferInstance,P,p,q ≫ e.inv,hp,
      isProjectiveCover_of_indecomposable k (hq.indecomposable k) _⟩,l,nz⟩

include k in
theorem cu_test (h : IsUnimodularCategory C) (v : Normalization k a (𝟙_ C)) :
    CU k a ↔ (η).f ≫ v.functional.f ≠ 0 := by
  refine ⟨?_,fun nz => ⟨h,v.functional,nz⟩⟩
  rintro ⟨_,l,hl⟩ eq
  obtain ⟨f,rfl⟩ := (representable k a h v.functional v.nonzero (𝟙_ C)).surjective l
  obtain ⟨r,hr⟩ := (TensorCategory.unitEndEquiv (C := C) (k := k)).surjective (End.of f)
  have hf : r • 𝟙 (𝟙_ C) = f := congrArg End.asHom hr
  let := a.isRightAdjoint
  let : I.Additive := Functor.additive_of_preserves_binary_products I
  let := ModuleAdjunction.rightAdjoint_kLinear k a
  apply hl
  change (η).f ≫ (I.map f ≫ v.functional).f = 0
  rw [← hf,Functor.map_smul,I.map_id]
  change (η).f ≫ ((r • 𝟙 (I.obj (𝟙_ C)).1) ≫ v.functional.f) = 0
  erw [Linear.smul_comp,id_comp,Linear.comp_smul,eq,smul_zero]

end CatLib.FusionCenter.Integrals
