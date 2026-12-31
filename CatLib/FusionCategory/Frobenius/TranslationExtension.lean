/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:33:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SubcoverCircles
public import CatLib.FusionCategory.Frobenius.SumCircles
public import CatLib.FusionCategory.Frobenius.OpenRefinement

/-! # Unramified descent across the auxiliary sum divisor -/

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

namespace FieldData

variable {F} {C : Subcover ℂ F.orderedAction M.target}

theorem endpoints (x : C.L) {a b : functions M.base} (e : C.i x * F.j b = F.j a)
    (g : M.ordered) (h : M.target g = 1) (u : M.Z) :
    a.val u * b.val (g.val • u) = a.val (g.val • u) * b.val u := by
  have m : M.target g⁻¹ = 1 := by rw [map_inv,h,inv_one]
  have t := congrArg (F.orderedAction g⁻¹) e
  rw [map_mul,show F.orderedAction g⁻¹ (C.i x) = C.i x from ((C.mem _).mp x.2) _ m] at t
  have r : a * M.stable.action g.val⁻¹ b = M.stable.action g.val⁻¹ a * b := by
    apply F.coord.injective
    rw [map_mul,map_mul,← F.equiv,← F.equiv]
    conv_lhs => rw [← e]
    change C.i x * F.j b * F.orderedAction g⁻¹ (F.j b) = F.orderedAction g⁻¹ (F.j a) * F.j b
    rw [← t,mul_right_comm]
  have v := congrArg (fun q : functions M.base => q.val u) r
  change a.val u * b.val (g.val⁻¹⁻¹ • u) = a.val (g.val⁻¹⁻¹ • u) * b.val u at v
  rwa [inv_inv] at v

theorem transverse_sum {i : Fin n} {v : Fin n → C.L}
    (eq : ∀ j, C.i (v j) = separated i F.z j) :
    ∃ U, Divisor v (X i : MvPolynomial (Fin n) ℂ) U ∧ Distinct C.τ U := by
  have n : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr F.positive.ne'
  have gal : Over F.orderedAction (fixedField ℂ (separated i F.z)) := by
    rw [separated_field i F.z n]
    exact F.galois
  obtain ⟨U,γ,t,h⟩ := F.sum_sweep i
  obtain ⟨ψ,r⟩ := F.coord.fractions.generic F.coord.injective gal
    (M.stable.action.comp M.ordered.subtype) (fun g => F.equiv g.val) (F.sumRing i)
    (F.sumRing_map i) t.units
  apply (t.transverse (F.sumRing_map i) r).subcover gal (separated_independent i F.independent n) eq
  intro x
  apply loop_of_endpoints F.coord.fractions r
  intro a b e
  exact Eventually.of_forall fun d => Eventually.of_forall fun l => by
    obtain ⟨g,m,v⟩ := h d l
    rw [v]
    exact endpoints x e g m _

theorem interior {V : ValuationSubring ℂ} {W : ValuationSubring N} [Infinite (IsLocalRing.ResidueField V)]
    {a : Form n → Nˣ} (T : Tame V W F.orderedAction F.z a m) :
    InteriorFree V F.z F.orderedAction M.target := by
  obtain ⟨C⟩ := subcover F.galois.constants M.target
  let i : Fin n := ⟨0,F.positive⟩
  have h (j) : separated i F.z j ∈ C.L :=
    C.invariant (separated_mem (invariants F.orderedAction) i T.fixed_var j)
  let v (j) : C.L := ⟨_,h j⟩
  have e (j) : C.i (v j) = separated i F.z j := rfl
  exact translation_free e F.galois F.independent T.nz T.gauss T.vertical
    (transverse_sum e) (fun _ => F.open_distinct)

end FieldData

end Refinement

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
