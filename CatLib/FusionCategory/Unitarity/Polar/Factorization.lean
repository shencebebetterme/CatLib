/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:49:28 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Polar.Tensorator
public import CatLib.CategoryTheory.Monoidal.StructureQuotient

/-! # The positive autoequivalence and categorified polar decomposition -/
@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [DaggerCategory C] [UnitaryMonoidalCategory C]
    [MonoidalCategory D] [Preadditive D] [Linear ℂ D] [CStarCategory D] [UnitaryMonoidalCategory D]

open Functor.Monoidal

/-- Reutter's positive representative, with the identity as underlying functor.
Both directions of the tensor comparison are positive. -/
def PositiveStructure (P : (𝟭 D).CoreMonoidal) : Prop :=
  ∀ X Y, Positive (P.μIso X Y).hom ∧ Positive (P.μIso X Y).inv

omit [MonoidalCategory C] [DaggerCategory C] [UnitaryMonoidalCategory C] in
theorem positive_extend (F : C ⥤ D) [F.EssSurj] (P : (𝟭 D).CoreMonoidal)
    (h : ∀ X Y, Positive (P.μIso (F.obj X) (F.obj Y)).hom) : PositiveStructure P := by
  intro X Y
  suffices t : Positive (P.μIso X Y).hom from ⟨t,t.inv⟩
  let x := F.objPreimage X
  let y := F.objPreimage Y
  let e : F.obj x ≅ X := phase (F.objObjPreimageIso X)
  let f : F.obj y ≅ Y := phase (F.objObjPreimageIso Y)
  have E : dagger e.inv = e.hom := (phase_unitary _).symm
  have K : dagger f.inv = f.hom := (phase_unitary _).symm
  let := P.toLaxMonoidal
  have t := (h x y).sandwich (e.inv ⊗ₘ f.inv)
  rw [tensor_dagger,E,K,← Category.assoc] at t
  have n : (e.inv ⊗ₘ f.inv) ≫ (P.μIso (F.obj x) (F.obj y)).hom =
      (P.μIso X Y).hom ≫ (e.inv ⊗ₘ f.inv) := μ_natural (𝟭 D) e.inv f.inv
  rw [n,Category.assoc,tensorHom_comp_tensorHom,e.inv_hom_id,f.inv_hom_id,id_tensorHom_id] at t
  erw [comp_id] at t
  exact t

theorem polar_structures (F : C ⥤ D) [F.IsEquivalence] (H : PreservesDagger F)
    (M : F.CoreMonoidal) :
    ∃ P : (𝟭 D).CoreMonoidal, PositiveStructure P ∧
      P.εIso.hom ≫ (unitaryPart H M).εIso.hom = M.εIso.hom ∧
      ∀ X Y, (P.μIso (F.obj X) (F.obj Y)).hom ≫ ((unitaryPart H M).μIso X Y).hom =
        (M.μIso X Y).hom := by
  obtain ⟨P,w,t⟩ := structure_quotient F.asEquivalence M (unitaryPart H M)
  refine ⟨P,positive_extend F P ?_,w,t⟩
  intro X Y
  have k : (P.μIso (F.obj X) (F.obj Y)).hom ≫ (phase (M.μIso X Y)).hom =
      (M.μIso X Y).hom := t X Y
  rw [← Iso.eq_comp_inv] at k
  rw [k,phase_cancel]
  exact modulus_positive _

def HasPolarFactorization (F : C ⥤ D) [F.Monoidal] : Prop :=
  ∃ (G : C ⥤ D) (_m : G.Monoidal) (P : (𝟭 D).CoreMonoidal) (i : F ≅ G ⋙ 𝟭 D),
    G.IsEquivalence ∧ IsUnitary G ∧ PositiveStructure P ∧
      letI := P.toLaxMonoidal
      i.hom.IsMonoidal

/-- Theorem 2.2. The argument only needs C*-endomorphism algebras in D. -/
theorem categorified_polar (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence]
    (G : C ⥤ D) (i : F ≅ G) (H : PreservesDagger G) : HasPolarFactorization F := by
  let := Functor.isEquivalence_of_iso i
  let M := coreMonoidalTransport i
  obtain ⟨P,h,u,t⟩ := polar_structures G H M
  let N := unitaryPart H M
  let m := N.toMonoidal
  refine ⟨G,m,P,i ≪≫ G.rightUnitor.symm,inferInstance,unitaryPart_unitary H M,h,?_⟩
  let := P.toLaxMonoidal
  constructor
  · change ε F ≫ i.hom.app _ ≫ 𝟙 _ = P.εIso.hom ≫ N.εIso.hom
    rw [comp_id]
    exact u.symm
  · intro X Y
    change μ F X Y ≫ i.hom.app _ ≫ 𝟙 _ =
      ((i.hom.app X ≫ 𝟙 _) ⊗ₘ (i.hom.app Y ≫ 𝟙 _)) ≫
        (P.μIso (G.obj X) (G.obj Y)).hom ≫ (N.μIso X Y).hom
    simp only [comp_id]
    rw [t]
    exact (natTransIsMonoidal_of_transport i).tensor X Y

end CatLib.Unitary
