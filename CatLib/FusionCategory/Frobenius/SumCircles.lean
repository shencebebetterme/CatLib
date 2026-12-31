/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:32:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumFunctions
public import CatLib.FusionCategory.Frobenius.ClosedPencils

/-! # Circles in the sum coordinate lift with trivial braid image -/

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

open CatLib.PlaneConfiguration PathGeometry Travel Topology
open ColoredBraid Sphere
variable {m : ℕ} {B G : Type} [CommRing B] [Group G]
    {e : B →+* R} {v : Fin n → R} {ρ : G →* RingAut R} {O S' : Subring R} [Algebra B ℂ]
    {H : Subgroup (Equiv.Perm (Fin n))} {J : Subgroup (RingAut S')}
    {P : Realized m e v ρ O S'} (A : Labels P H J)
variable {ι : Type*} {D : Type} [Group D] {w : Fin n → ι} [IsDomain R]
    {p : ℕ} {lab : Labels P (colorPerm w) J} {pos : 0 < m}
    {f : stabilizer w →* D}

namespace Refinement

variable (M : Refinement p lab pos f)

open Filter Mixed Mixed.Loops
open scoped unitInterval
variable {M} {N : Type} [Field N] [Algebra ℂ N] (F : FieldData M N) (i : Fin n)

def sumCircle (hn : 0 < n) (a : Space n) (l : ℕ) : C(Circle,Space n) :=
  ⟨fun t => normalize hn ⟨a.val,a.2.1⟩ ⟨(radius l).val * t.val,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (radius l).2.1.ne') t.coe_ne_zero⟩,
    continuous_normalize hn continuous_const
      ((continuous_const.mul continuous_subtype_val).subtype_mk _)⟩

theorem viewed_circle (hn : 0 < n) (a : Space n) (l : ℕ) :
    walk (viewed f) ((travel (sumCircle hn a l)).map (forget _).continuous) = 1 := by
  rw [← walk_refl (braids f) (returnMap w (forget _ a))]
  apply walk_ext (braids f)
  intro t
  exact adjust_twice hn (forget (colorPerm w) a).val
    ((radius l).val * (round t : ℂ)) (mass _ (basePoint w))

def target (M : Refinement p lab pos f) : M.ordered →* D :=
  M.d.comp M.ordered.subtype

theorem lift_circle (M : Refinement p lab pos f) (hn : 0 < n) (a : Space n) (l : ℕ) :
    ∃ γ : C(I,M.Z), M.base ∘ γ = travel (sumCircle hn a l) ∧
      ∃ g : M.ordered, M.target g = 1 ∧ γ 1 = g.val • γ 0 := by
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  obtain ⟨γ,g,q,r,t,_⟩ := M.lift_common (travel (sumCircle hn a l))
  have e : M.d g.val = 1 := by
    simpa using M.joint.orders t (m := 1) (by rw [pow_one,viewed_circle])
  exact ⟨γ,q,g,e,r⟩

theorem FieldData.sum_sweep :
    ∃ (U : Ultrafilter (Space n)) (γ : Space n → ℕ → C(I,M.Z)),
      Sweep U towards (functions M.base).subtype (F.sumRing i)
        (fun a => separated i a.val) γ i 1 ∧ ∀ a l, ∃ g : M.ordered,
          M.target g = 1 ∧ γ a l 1 = g.val • γ a l 0 := by
  obtain ⟨U,u⟩ := F.sum_directions i
  choose γ eq h using M.lift_circle F.positive
  have ev (a : Space n) (j : Fin n) (l : ℕ) (t : I) :
      ((F.sumRing i (X j)).val.comp (γ a l)) t =
        if j = i then (radius l).val * (round t : ℂ) else separated i a.val j := by
    rw [ContinuousMap.comp_apply,F.sumRing_value,show M.base (γ a l t) =
      sumCircle F.positive a l (round t) from congrFun (eq a l) t]
    by_cases e : j = i
    · rw [separated,ite_eq_left e,ite_eq_left e]
      exact shift_sum F.positive ⟨_,a.2.1⟩ _
    rw [separated,ite_eq_right e,ite_eq_right e,separated,ite_eq_right e]
    exact shift_diff ⟨_,a.2.1⟩ _ _ _
  refine ⟨U,γ,⟨u,F.sumRing_C i,?_,?_⟩,h⟩
  · intro a j
    apply limit_iff.mpr
    intro w
    by_cases e : j = i
    · rw [erase,ite_eq_left e]
      exact (radial_limit (d := fun t => (round t : ℂ)) round.continuous.subtype_val w).congr'
        (Eventually.of_forall fun l => ((ev a j l (w l)).trans (ite_eq_left e)).symm)
    rw [erase,ite_eq_right e]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun l => ((ev a j l (w l)).trans (ite_eq_right e)).symm)
  intro a
  exact Eventually.of_forall fun l => winds 1 (c := (radius l).val)
    (Complex.ofReal_ne_zero.mpr (radius l).2.1.ne')
    (fun t => by rw [pow_one]; exact (ev a i l t).trans (ite_eq_left rfl))

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
