/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:56:46 +08:00
-/
module

public import CatLib.Models.SlTwo.TadpoleGauge
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso

/-! # Intertwining the generator on an arbitrary linear comparison -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Tadpole
open CategoryTheory MonoidalCategory TensorLink
open scoped Classical
set_option maxHeartbeats 1500000
variable {r : ℕ}
local notation "J" => Fin (r+1)
open Category Limits MonoidalPreadditive
set_option synthInstance.maxSize 4096
set_option backward.defeqAttrib.useBackward true
variable {k : Type} [Field k] [IsAlgClosed k]
    {C : Type*} [Category.{0} C] [FusionCategory k C] {X : C} (G : Graph k r X)
variable {D : Type*} [Category.{0} D] [FusionCategory k D] {Y : D}
    [ExactPairing X X] [ExactPairing Y Y] {G} {H : Graph k r Y}
    (B : Edges G) (T : Edges H)
variable (F : C ⥤ D) [F.Additive] (e : ∀ i, H.obj i ≅ F.obj (G.obj i))
    (s : Fin (r+1) → Fin (r+1) → kˣ)
set_option backward.isDefEq.respectTransparency false

namespace Edges

def forward (i : J) : H.obj i ⊗ Y ⟶ F.obj (G.obj i ⊗ X) :=
  ∑ j, (s i j : k) • (T.v i j ≫ (e j).hom ≫ F.map (B.u i j))

theorem inc_forward (i j : J) :
    T.u i j ≫ B.forward T F e s i = (s i j : k) • ((e j).hom ≫ F.map (B.u i j)) := by
  by_cases z : step i j = 0
  · rw [(T.zero i j z).1,(B.zero i j z).1,zero_comp,F.map_zero,comp_zero,smul_zero]
  rw [forward,Preadditive.comp_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
    Linear.comp_smul,← assoc,T.on i j z,id_comp]
  intro l _ n
  rw [Linear.comp_smul,← assoc,T.off i j l n.symm,zero_comp,smul_zero]

theorem forward_proj (i j : J) :
    B.forward T F e s i ≫ F.map (B.v i j) = (s i j : k) • (T.v i j ≫ (e j).hom) := by
  by_cases z : step i j = 0
  · rw [(T.zero i j z).2,(B.zero i j z).2,zero_comp,F.map_zero,comp_zero,smul_zero]
  rw [forward,Preadditive.sum_comp,Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
    Linear.smul_comp,assoc,assoc,← F.map_comp,B.on i j z,F.map_id,comp_id]
  intro l _ n
  rw [Linear.smul_comp,assoc,assoc,← F.map_comp,B.off i l j n,F.map_zero,comp_zero,comp_zero,smul_zero]

def comparison (i : J) : H.obj i ⊗ Y ≅ F.obj (G.obj i ⊗ X) where
  hom := B.forward T F e s i
  inv := ∑ j, (s i j : k)⁻¹ • (F.map (B.v i j) ≫ (e j).inv ≫ T.u i j)
  hom_inv_id := by
    rw [Preadditive.comp_sum,← T.total i]
    apply Finset.sum_congr rfl
    intro j _
    rw [Linear.comp_smul,← assoc,forward_proj,Linear.smul_comp,assoc,Iso.hom_inv_id_assoc,
      inv_smul_smul₀ (Units.ne_zero _)]
  inv_hom_id := by
    rw [Preadditive.sum_comp,← F.map_id,← B.total i,F.map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Linear.smul_comp,assoc,assoc,inc_forward,Linear.comp_smul,Linear.comp_smul,
      Iso.inv_hom_id_assoc,inv_smul_smul₀ (Units.ne_zero _),F.map_comp]

variable [F.Linear k]

theorem link :
    ∃ P : TensorLink F X Y, ∀ i,
      (e i).hom ▷ Y ≫ (P.app (G.obj i)).hom = B.forward T F e s i := by
  let L := F ⋙ tensorRight Y
  let M := tensorRight X ⋙ F
  have p (a : SimpleClass C) : ∃ w : L.obj a.rep ≅ M.obj a.rep,
      ∀ i (t : G.label i = a),
        (e i).hom ▷ Y ≫ L.map (eqToHom (congrArg SimpleClass.rep t)) ≫ w.hom =
          B.forward T F e s i ≫ M.map (eqToHom (congrArg SimpleClass.rep t)) := by
    obtain ⟨i,rfl⟩ := G.label.surjective a
    refine ⟨whiskerRightIso (e i).symm Y ≪≫ B.comparison T F e s i,fun j h => ?_⟩
    obtain rfl := G.label.injective h
    simp [comparison,L,M]
  choose u h using p
  let v := Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) L M u
  refine ⟨⟨fun A => v.app A,fun f => v.hom.naturality f⟩,fun i => ?_⟩
  change (e i).hom ▷ Y ≫ v.hom.app (G.label i).rep = _
  unfold v
  rw [Semisimple.isoOfSimpleComponents_hom_app]
  simpa [L,M] using h (G.label i) i rfl

end Edges

end CatLib.SlTwo.Tadpole
