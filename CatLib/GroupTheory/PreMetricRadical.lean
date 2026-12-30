/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:40:12 +08:00
-/
module

public import CatLib.GroupTheory.PreMetricReindex
public import CatLib.GroupTheory.PreMetricGroup
public import CatLib.GroupTheory.QuadraticBicharacter
public import Mathlib.Algebra.Group.Subgroup.Map

/-! # The radical of a finite pre-metric group

The kernel of the polarization homomorphism is functorial under
isometries. On this subgroup the quadratic function restricts to a
character with values of order dividing two.
-/

@[expose] public section
namespace CatLib.PreMetricForm
open AbelianThreeCocycle

variable {k G H : Type*} [Field k] [CommGroup G] [Finite G] [CommGroup H] [Finite H]

@[ext] theorem ext {Q R : PreMetricForm k G} (h : ∀ x, Q.q x = R.q x) : Q = R := by
  cases Q
  cases R
  congr
  exact funext h

variable (Q : PreMetricForm k G)

/-- The radical of the symmetric polarization. -/
def radical : Subgroup G := (bilinear Q.toQuadraticForm).ker

theorem mem_radical (x : G) : x ∈ Q.radical ↔ ∀ y, polarization Q.q x y = 1 :=
  ⟨fun h y => DFunLike.congr_fun (show bilinear Q.toQuadraticForm x = 1 from h) y,
    fun h => MonoidHom.ext h⟩

theorem isMetric_iff_radical_eq_bot : Q.IsMetric ↔ Q.radical = ⊥ := by
  rw [eq_bot_iff]
  exact ⟨fun h x hx => h x ((Q.mem_radical x).mp hx),
    fun h x hx => h ((Q.mem_radical x).mpr hx)⟩

/-- The restriction of the quadratic form to the radical is multiplicative. -/
def radicalCharacter : Q.radical →* kˣ :=
  MonoidHom.mk' (fun x => Q.q x.val) fun x y =>
    div_eq_one.mp ((Q.mem_radical x.val).mp x.property y.val)

theorem radicalCharacter_sq (x : Q.radical) : Q.radicalCharacter x ^ 2 = 1 := by
  rw [sq]
  exact (bilinear_self Q.toQuadraticForm x.val).symm.trans
    ((Q.mem_radical x.val).mp x.property x.val)

variable {Q} {R : PreMetricForm k H} (e : G ≃* H) (h : ∀ x, R.q (e x) = Q.q x)
include h

theorem isMetric_iff_of_isometry : Q.IsMetric ↔ R.IsMetric := by
  rw [← R.isMetric_reindex_iff e, show R.reindex e = Q from ext h]

theorem mem_radical_iff_of_isometry (x : G) : e x ∈ R.radical ↔ x ∈ Q.radical := by
  rw [R.mem_radical, Q.mem_radical, e.surjective.forall]
  simp only [polarization, ← map_mul, h]

theorem map_radical : Q.radical.map e.toMonoidHom = R.radical := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [mem_radical_iff_of_isometry e h]
  exact ⟨fun ⟨w, hw, t⟩ => e.injective t ▸ hw, fun hx => ⟨x, hx, rfl⟩⟩

def radicalEquiv : Q.radical ≃* R.radical :=
  (e.subgroupMap Q.radical).trans (MulEquiv.subgroupCongr (map_radical e h))

@[simp] theorem radicalEquiv_apply (x : Q.radical) : (radicalEquiv e h x).val = e x.val :=
  rfl

theorem radicalEquiv_character (x : Q.radical) :
    R.radicalCharacter (radicalEquiv e h x) = Q.radicalCharacter x := h x.val

end CatLib.PreMetricForm
