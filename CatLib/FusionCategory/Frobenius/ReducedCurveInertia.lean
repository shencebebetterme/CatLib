/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:25:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualOrders
public import CatLib.FusionCategory.Frobenius.ValuedConfiguration

/-! # The power bound on all curves of the reduced cover -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension Mixed
variable {S L K E : Type} [CommRing S] [Field L] [Field K] [Field E] {p : ℕ} {j : S →+* K}
open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial
variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l : Type} [Field l] [Finite l]
    [Algebra (AlgebraicClosure l) K]

local notation "𝕜" => AlgebraicClosure l
open Filter Topology

variable {P : NormalExtension (Base w l)} {A : Constants P l}
    {M : Frame A K} {Y : RootFrame P}

namespace Frame

variable (M Y) [ExpChar K p] (d : PureExtension M.j p)
open IsLocalRing
variable {N G : Type} [Field N] [Algebra ℂ N] [Group G]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z : Fin n → N}
    {φ : G →* RingAut N} {Δ : Subgroup G}
variable (b : SpecialFiber V W (AlgebraicClosure l) (M.x Y) (colorPerm w) Δ φ z) [Finite G]
variable {M Y} {u : P.S →+* E} (r : LocalPoint M.j u p) (U : ValuationSubring E)
    {a : Form n → Nˣ} {m : ℕ}

theorem reduces (g : A.degree.ker) {x y : W} (h : φ (reduction d b g) x.val = y.val) :
    b.ψ y = (M.automorphism Y d g).val (b.ψ x) :=
  (congrArg b.ψ (show y = b.st.action (reduction d b g) x from Subtype.ext h.symm)).trans
    (b.action _ x)

theorem reduces_ordered (g : A.degree.ker) (h : g.val ∈ Y.perm.ker) : reduction d b g ∈ Δ := by
  apply b.is_ordered
  intro i
  rw [show b.ψ (b.st.action (reduction d b g) ⟨_,b.gauss.vars i⟩) =
    (M.automorphism Y d g).val (b.ψ ⟨_,b.gauss.vars i⟩) from b.action _ _,b.variable_eq]
  change (M.automorphism Y d g).val (M.j (Y.root i)) = M.j (Y.root i)
  rw [M.restrict,← Y.act,show Y.perm g.val = 1 from h]; rfl

theorem inert [ExpChar E p] (g : A.degree.ker)
    (t : E ≃+* E) (small : ∀ v ∈ U, U.valuation (t v - v) < 1)
    (e : ∀ s, u (g.val • s) = t (u s))
    {D : Subring N} (h : D ≤ centerRing r b.ψ U) :
    ∃ ψ : D →+* ResidueField U, ∀ x y : D, φ (reduction d b g) x.val = y.val → ψ x = ψ y := by
  let σ := (M.automorphism Y d g).val.toRingEquiv
  exact ⟨(residue U).comp (centerMap r b.ψ U h),
    center_equivariant r b.ψ U σ t _ (fun s => ⟨_,(M.restrict Y d g s).symm,e s⟩)
      (fun _ _ => reduces d b g) small h⟩

variable [Infinite (ResidueField V)] [Fact p.Prime] [CharP l p]

theorem curve_orders (T : Tame V W (φ.comp Δ.subtype) z a m)
    (g : A.degree.ker) (c : g.val ∈ P.curveInertia (divisor w l))
    (h : g.val ∈ Y.perm.ker) : reduction d b g ^ m = 1 := by
  let j : Δ := ⟨_,reduces_ordered d b g h⟩
  obtain ⟨F,_,_,x,u,v,t,nz,above,_,_,small,e⟩ := curve_pow c m
  have : CharP (AlgebraicClosure F) p := charP_of_injective_ringHom
    (u.comp (A.i.comp (algebraMap l 𝕜))).injective p
  obtain ⟨r⟩ := d.local_point u
  have ne : u (algebraMap _ _ (divisor w l)) ≠ 0 :=
    (above _).symm ▸ (map_ne_zero_iff _ (algebraMap F _).injective).mpr nz
  obtain ⟨i,s⟩ := center_chart b r v T.nz ne T.val
  obtain ⟨ψ,fix⟩ := inert d b r v (g^m) t.toRingEquiv small e (center_integral _ _ _ s)
  rw [map_pow] at fix
  exact congrArg (fun u : Δ => u.val) (T.order j ψ fix)

end Frame

end Detectors

end CatLib.Frobenius.External.Companion.Specialization
