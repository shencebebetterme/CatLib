/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:29:57 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.LineTransport
public import CatLib.FusionCategory.Frobenius.SlotOrbit
public import CatLib.FusionCategory.Frobenius.LineScales
public import CatLib.CategoryTheory.Linear.ScaleIso

/-! # Recovering the actual vertex matrices of a marked tensor equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory CatLib.Recoupling FusionChannels VertexGauge
open CatLib.Frobenius CatLib.Frobenius.BraidCoordinates
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}


/-- Effect of rescaling the three identifications of a vertex. -/
theorem _root_.CatLib.Recoupling.mapVertex_scale
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (F : C ⥤ D) [F.Monoidal] {X Y Z : C} {X' Y' Z' : D}
    (x : F.obj X ≅ X') (y : F.obj Y ≅ Y') (z : F.obj Z ≅ Z')
    (v : Z ⟶ X ⊗ Y) (s t r : kˣ) :
    mapVertex F (scaleIsoByUnit s x) (scaleIsoByUnit t y) (scaleIsoByUnit r z) v =
      (↑(s*t/r) : k) • mapVertex F x y z v := by
  simp only [mapVertex,scaleIsoByUnit,MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul,smul_smul,
    Units.val_div_eq_div_val,Units.val_mul,Units.val_inv_eq_inv_val]
  rw [div_eq_mul_inv,mul_comm (↑s : k)]

namespace Recoupling
variable {P : N.Recoupling k} {F : P.Space ⥤ P.Space} [F.Monoidal]

theorem Carries.rescale {u : N.VertexGauge k}
    (h : P.Carries F id (fun a b c => (N.vertexAction k a b c u).val)) (s : LineScales N k) :
    P.Carries F id (fun a b c => (N.vertexAction k a b c (s.gauge * u)).val) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨fun a => scaleIsoByUnit (s.z a) (j a),?_⟩
  intro a b c i
  rw [mapVertex_scale,hj,Finset.smul_sum]
  dsimp only [id_eq]
  by_cases p : N.allows a b c i
  · apply Finset.sum_congr rfl
    intro l _
    rw [smul_smul,map_mul,Units.val_mul,Matrix.mul_apply]
    simp [s.active a b c i _ p,LineScales.ratio]
  · simp only [VertexGauge.inactive _ _ _ _ _ _ p]
    simp [Recoupling.slotVertex,N.slotVertex_eq_zero k _ _ _ _ p]

end Recoupling

namespace RigidForm
variable [IsAlgClosed k] (P : N.RigidForm k) (F : P.Space ⥤ P.Space)
    [F.Monoidal] [F.Full] [F.Faithful] [F.Additive] [F.Linear k]

theorem carries_gauge (h : ∀ a, Nonempty (F.obj (P.line a) ≅ P.line a)) :
    ∃ u : N.VertexGauge k, u • P.data = P.data ∧
      P.data.Carries F id (fun a b c => (N.vertexAction k a b c u).val) := by
  obtain ⟨j,unit⟩ := unit_lines P P F h
  let B := transportedSlots P P F j
  refine ⟨gauge B,gauge_of_transport P P F j unit,j,?_⟩
  intro a b c i
  change mapVertex F (j a) (j b) (j c) (N.slotVertex k a b c i) =
    ∑ l, (N.vertexAction k a b c (gauge B)).val i l • N.slotVertex k a b c l
  rw [← slotVertex_tensorator]
  by_cases p : N.allows a b c i
  · have e : N.slotVertex k a b c i = N.slotBasis k a b c ⟨i,p⟩ :=
      (N.slotBasis_apply k a b c ⟨i,p⟩).symm
    rw [e,gauge_slot B (normalized_transport P P F j unit)]
    exact (transportedSlots_apply P P F j a b c _).symm
  · simp [N.slotVertex_eq_zero k a b c i p,mapVertex]

end RigidForm
end CatLib.FusionMultiplicity.Rules
