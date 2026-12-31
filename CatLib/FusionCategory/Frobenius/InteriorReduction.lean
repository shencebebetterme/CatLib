/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:34:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TranslationExtension
public import CatLib.FusionCategory.Frobenius.ReducedCurveInertia

/-! # The reduced finite quotient has no interior ramification -/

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

variable [Fact p.Prime] [CharP l p] {Q : Type} [Group Q] (q : G →* Q)

theorem unramified (nz : (n : ResidueField V) ≠ 0)
    (free : InteriorFree V z (φ.comp Δ.subtype) (q.comp Δ.subtype))
    (g : A.degree.ker) (m : g.val ∈ P.inertia (divisor w l)) : q (reduction d b g) = 1 := by
  let j : Δ := ⟨_,reduces_ordered d b g (Y.unramified _ m)⟩
  obtain ⟨E,_,y,ne,e⟩ := m
  let F := AlgebraicClosure E
  let u := (algebraMap E F).comp y
  have : CharP F p := charP_of_injective_ringHom
    (u.comp (A.i.comp (algebraMap l 𝕜))).injective p
  have nzu : u (algebraMap _ _ (divisor w l)) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap E F).injective).mpr ne
  obtain ⟨r⟩ := d.local_point u
  let H := centerRing r b.ψ (⊤ : ValuationSubring F)
  have sub : (r.evaluate b.ψ).dom ≤ H := fun _ h =>
    (mem_center _ _ _).mpr ⟨h,by simp⟩
  obtain ⟨ψ,h⟩ := inert d b r ⊤ g (RingEquiv.refl F)
    (fun _ _ => by simp) (fun s => congrArg (algebraMap E F) (e s)) (le_refl H)
  refine free H (scalar_mem b r ⊤) (fun i => sub (coordinate_mem b r i))
    (fun i k t => ?_) (center_integral _ _ _ (le_refl H)) _ ψ j h
  apply sub
  apply inverse_form b r nz (c := some (some ⟨(i,k),t⟩))
  rw [form_map]
  exact sub_ne_zero.mpr ((Y.distinct_at u nzu).ne t)

theorem reduced_bounded [Infinite (ResidueField V)] [IsAlgClosed K]
    (T : Tame V W (φ.comp Δ.subtype) z a m)
    (free : InteriorFree V z (φ.comp Δ.subtype) (q.comp Δ.subtype)) (sur : Surjective q) :
    Bounded (divisor w l) Y.perm.ker m (q.comp (reduction d b)) := by
  refine ⟨sur.comp (reduction_onto d b),?_,unramified d b q T.nz free,fun g c h => ?_⟩
  · apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    refine Filter.mem_of_superset ((reduction_op d b).mem_nhds
      (MonoidHom.mem_ker.mpr (map_one (reduction d b)))) ?_
    intro x hx
    exact MonoidHom.mem_ker.mpr (by
      rw [MonoidHom.comp_apply,show reduction d b x = 1 from hx,map_one])
  rw [MonoidHom.comp_apply,← map_pow,curve_orders d b T g c h,map_one]

end Frame

end Detectors

end CatLib.Frobenius.External.Companion.Specialization
