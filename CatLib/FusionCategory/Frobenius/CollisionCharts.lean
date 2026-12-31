/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:45:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.VanishingForms
public import CatLib.FusionCategory.Frobenius.DiagonalCover

/-! # Limits of the base functions at a collision -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Shrinking Filter Topology
open scoped unitInterval

variable {α : Type} {u : Ultrafilter α} {V : ValuationSubring ℂ}
    {z : α → I → Space n} {Z : Set (Form n)}

variable {B G : Type} [CommRing B] [Algebra B ℂ] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {T : Subring R} {m : ℕ}
    {c : Form n → Rˣ} (val : ∀ b, (c b).val = form v b)
    (P : Realized m e v ρ (openBase e (weight c)) T)

include val

theorem eval_form :
    let _ := scalarTower P.params P.layer.le
    ∀ (φ : Point B T) (b : Form n) (d : T), d.val = (c b).val →
      φ.hom d = form (P.project φ).val b := by
  intro _ φ b d eq
  have t : d = form P.var b := by
    apply Subtype.ext
    rw [eq,val]
    exact (form_map T.subtype P.var b).symm
  rw [t]
  exact form_map φ.hom.toRingHom _ _

theorem eval_ratio :
    let _ := scalarTower P.params P.layer.le
    ∀ (φ : Point B T) (a b : Form n) (d : T), d.val = (c a / c b).val →
      φ.hom d = form (P.project φ).val a / form (P.project φ).val b := by
  intro _ φ a b d eq
  let x : T := ⟨_,P.layer.le (direct val e b)⟩
  have unit : IsUnit x := by
    apply IsUnit.of_mul_eq_one (⟨_,P.layer.le (inverse val e b)⟩ : T)
    exact Subtype.ext (show form v b * ((c b)⁻¹).val = 1 by rw [← val,Units.mul_inv])
  rw [← eval_form val P φ b x (val _).symm]
  apply (eq_div_iff (unit.map φ.hom).ne_zero).mpr
  rw [← map_mul]
  apply eval_form val P
  change d.val * form v b = _
  rw [eq,← val,← Units.val_mul,div_mul_cancel]

theorem base_limits (sc : ∀ a, algebraMap B ℂ a ∈ V)
    (h : Direction u V z Z) {i : Choice (Form n)} (good : Priority Z i) :
    let _ := scalarTower P.params P.layer.le
    ∀ l : α → I → Point B T, (∀ j t, P.project (l j t) = z j t) →
    baseRing e (weight c) i ≤ limits u (fun j t => (l j t).hom.toRingHom) V := by
  intro _ l path
  apply Arrangement.generates
  · intro a
    exact ⟨algebraMap B T a,⟨_,sc a,fun t => by
      simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,AlgHom.commutes] using
        (tendsto_const_nhds (x := algebraMap B ℂ a) (f := (u : Filter α)))⟩,rfl⟩
  intro s b hb
  let a := (i s).val
  let d : T := ⟨_,P.layer.le (every c e a b)⟩
  obtain ⟨r,mem,t⟩ := h.ratio a b (good s b hb)
  refine ⟨d,⟨r,mem,fun q => ?_⟩,rfl⟩
  exact (t q).congr' (Eventually.of_forall fun j => by
    change _ = (l j (q j)).hom d
    rw [eval_ratio val P _ a b d rfl,path])

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
