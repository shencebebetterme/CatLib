/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:52:40 +08:00
-/
module

public import CatLib.Modular.WZW.SurvivingSupport
public import CatLib.Modular.WZW.AlcoveSummand
public import CatLib.TensorCategory.Ribbon.SupportedGenerators

/-! # Generation of surviving lines without a character formula

If a highest sum survives, both factors survive. Indeed the sum line
splits off before taking the trace quotient, and the trace radical is
a tensor ideal. Every surviving label therefore admits a factorization
using only surviving fundamental labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)

/-- Lift a splitting between image objects along a fully faithful functor. -/
def liftRetract {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    [F.Full] [F.Faithful] (X Y : C) (e : Retract (F.obj X) (F.obj Y)) : Retract X Y :=
  ⟨F.preimage e.i, F.preimage e.r, by
    apply F.map_injective
    rw [F.map_comp, F.map_preimage, F.map_preimage, e.retract, F.map_id]⟩

def lineRetract {a b c : Weight t k}
    (r : Retract c.integrableModule (a.integrableModule ⊗ b.integrableModule)) :
    Retract (h.line c) (h.line a ⊗ h.line b) :=
  liftRetract h.cactus.good.ι _ _ r

def survivorRetract {a b c : h.Survivor}
    (r : Retract c.val.integrableModule (a.val.integrableModule ⊗ b.val.integrableModule)) :
    Retract (h.survivingLine c) (h.survivingLine a ⊗ h.survivingLine b) :=
  (liftRetract h.balancing.ribbonObjects.ι (h.ribbonLine c.val c.property)
    (h.ribbonLine a.val a.property ⊗ h.ribbonLine b.val b.property) (h.lineRetract r)).map
    h.ambientProjection

local notation "T" => h.pivotal.cyclicTrace ℂ

theorem trace_zero_iff (a : Weight t k) :
    (T).tr (h.line a) (𝟙 _) = 0 ↔ h.dimension a = 0 := by
  have e := h.unit_eq_smul_iff (h.pivotal.leftTrace (𝟙 (h.line a))) 0
  rw [zero_smul] at e
  exact e

/-- If the product contains a non-negligible alcove simple, then its first
factor has nonzero dimension. -/
theorem dimension_ne_zero_of_retract {a b c : Weight t k}
    (r : Retract c.integrableModule (a.integrableModule ⊗ b.integrableModule))
    (hc : h.dimension c ≠ 0) : h.dimension a ≠ 0 := by
  intro ha
  have e := ((T).isZero_project_iff (indecomposable_of_simple (h.line a))).mpr
    ((h.trace_zero_iff a).mpr ha)
  rw [IsZero.iff_id_eq_zero, ← (T).project.map_id, (T).map_zero_iff] at e
  let d := h.lineRetract r
  have z := h.pivotal.radical_tensor ℂ e (𝟙 (h.line b)) (d.r ≫ d.i)
  rw [id_tensorHom, whiskerLeft_id, Category.id_comp, (T).cyclic, d.retract] at z
  exact hc ((h.trace_zero_iff c).mp z)

theorem dimension_ne_zero_of_sum (a b c : Weight t k) (eq : a.val + b.val = c.val)
    (hc : h.dimension c ≠ 0) : h.dimension a ≠ 0 ∧ h.dimension b ≠ 0 :=
  ⟨h.dimension_ne_zero_of_retract (a.retract_sum b c eq).some hc,
   h.dimension_ne_zero_of_retract (b.retract_sum a c ((add_comm _ _).trans eq)).some hc⟩

/-- The nonzero-dimensional labels form a lower set in the coordinatewise
order on Dynkin labels. -/
theorem dimension_ne_zero_of_le {a b : Weight t k} (le : a.val ≤ b.val)
    (hb : h.dimension b ≠ 0) : h.dimension a ≠ 0 := by
  let x := b.val - a.val
  have e : a.val + x = b.val := funext fun i => Nat.add_sub_of_le (le i)
  have hx := b.property
  rw [← e, t.level_add] at hx
  exact (h.dimension_ne_zero_of_sum a ⟨x,(Nat.le_add_left _ _).trans hx⟩ b e hb).1

/-- Restrict a generating family to its surviving labels. -/
def survivingGenerator {I : Type*} (g : I → Weight t k)
    (j : {i // h.dimension (g i) ≠ 0}) : h.Survivor := ⟨g j.val, j.property⟩

/-- Every surviving simple is a summand of a word whose letters survive. -/
theorem generates_survivors {I : Type*} (g : I → Weight t k) (hg : Weight.AdditiveGenerators g)
    (a : h.Survivor) : ∃ w, Nonempty (Retract (h.survivingLine a)
      (generatorWord (h.survivingLine ∘ h.survivingGenerator g) w)) := by
  let G := h.survivingLine ∘ h.survivingGenerator g
  let P := fun x : Weight t k => ∀ hx : h.dimension x ≠ 0, ∃ w,
    Nonempty (Retract (h.survivingLine ⟨x,hx⟩) (generatorWord G w))
  refine hg.induction (P := P) ?_ ?_ a.val a.property
  · exact fun _ => ⟨[], ⟨Retract.ofIso h.survivingVacuumIso⟩⟩
  · intro i x y eq ih hy
    obtain ⟨hi,hx⟩ := h.dimension_ne_zero_of_sum _ _ _ eq hy
    obtain ⟨w,⟨r⟩⟩ := ih hx
    obtain ⟨d⟩ := x.retract_sum (g i) y ((add_comm _ _).trans eq)
    let e := h.survivorRetract (a := ⟨x,hx⟩) (b := ⟨g i,hi⟩) (c := ⟨y,hy⟩) d
    refine ⟨w ++ [⟨i,hi⟩], ?_⟩
    unfold generatorWord
    rw [List.foldl_append]
    exact ⟨e.trans (r.map (tensorRight (G ⟨i,hi⟩)))⟩

end CatLib.WZW.DynkinType.LongestAction
