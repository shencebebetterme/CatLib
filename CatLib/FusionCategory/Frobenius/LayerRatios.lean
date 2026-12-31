/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:54:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HorizontalRefinement
public import CatLib.FusionCategory.Frobenius.LayerOrders

/-! # Lifting pivot roots into the field of a common cover -/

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

section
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

variable {M} {N : Type} [Field N] [Algebra ℂ N]

theorem FieldData.rooted (F : FieldData M N) (b : Fin (n+1) → Form n)
    (t : ∀ i : Fin n, ∃ a : S', a.val ^ m * form v (b i.succ) = form v (b i.castSucc)) :
    ∃ y : Fin n → N, y ^ m = ratios b F.z := by
  choose a h using t
  refine ⟨F.fromLayer ∘ a,funext fun i => ?_⟩
  have e : a i ^ m * form P.var (b i.succ) = form P.var (b i.castSucc) := by
    apply S'.subtype_injective
    rw [map_mul,map_pow,form_map,form_map]
    exact h i
  have r := congrArg F.fromLayer e
  rw [map_mul,map_pow,form_map,form_map,show F.fromLayer ∘ P.var = F.z from
    funext F.layer_var] at r
  exact (eq_div_iff (detect F.independent (Nat.cast_ne_zero.mpr F.positive.ne') _)).mpr r

end Refinement

end

open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {p m : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
variable {H : Subgroup (Equiv.Perm (Fin n))} {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0}
    {L : IntermediateField k K} {y : Form n → Kˣ} {Y : Form n → (W p K)ˣ}
    {f : ∀ i, Flag k (values (units h hn)) i n}

variable [Algebra.IsAlgebraic (fieldOf k (units h hn)) K]
    [Algebra (fieldOf k (units h hn)) L] [IsScalarTower (fieldOf k (units h hn)) L K]
    [FiniteDimensional (fieldOf k (units h hn)) L] [IsGalois (fieldOf k (units h hn)) L]
    [IsAlgClosed K] [IsAlgClosed k]
    (A : Layer m (units h hn) y L f) (B : LiftData k m (units h hn) y (forms p h hn) Y)
variable [Algebra (W p k) ℂ] (U : A.Algebraized B)
    (P : Realized m (embed p k K) (coords p x)
      (lift p (action (fieldOf k (units h hn)))) (openBase (embed p k K) (weight (forms p h hn)))
      (A.total B))


open CatLib.PlaneConfiguration ColoredBraid Sphere
variable {ι : Type*} {w : Fin n → ι} {D : Type} [Group D] {t : stabilizer w →* D}

omit [IsAlgClosed k] [Algebra (W p k) ℂ] in
theorem layer_roots (i : Choice (Form n)) (j : Fin n) :
    ∃ a : A.total B, a.val ^ m * form (coords p x) ((f i).pivot j.succ) =
      form (coords p x) ((f i).pivot j.castSucc) := by
  have a := opens f (embed p k K) B.root
  have mem := (A.lift_frames B).local_coord i j B.tame
    ((A.lift_base B).le_local i (a.direct i j))
  refine ⟨⟨_,(A.lift_frames B).atlas.local_le i mem⟩,?_⟩
  change (axes f Y i j).val ^ m * _ = _
  rw [axes,Flag.coord,ratio_power B.root,← val_forms p h hn,← val_forms p h hn,
    ← Units.val_mul,div_mul_cancel]

include U P in
theorem lifted_axes (st : Invariant x (colorPerm w) L) (full : Full k x (colorPerm w))
    (pos : 0 < n) (large : n < p) (kill : ∀ b ∈ twists (stabilizer w), t b ^ m = 1)
    (i : Choice (Form n)) :
    let lab := labels full (stable A B st) P
    ∀ M : Refinement p lab A.pos t, ∀ {N : Type} [Field N] [Algebra ℂ N] (F : M.FieldData N),
    ∃ z : Fin n → N, z ^ m = ratios (f i).pivot F.z ∧
      ∀ j : Fin n, ∃ W, Mixed.Divisor z (X j : MvPolynomial (Fin n) ℂ) W ∧
        Mixed.Distinct (F.orderedAction.comp (Mixed.keeps F.orderedAction z).subtype) W := by
  intro _ M N _ _ F
  obtain ⟨z,e⟩ := F.rooted (f i).pivot (layer_roots A B i)
  have c := layer_orders A B U P st full pos large kill M
  exact ⟨z,e,fun j => F.axis (spanning h hn (f i)) c e j⟩

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
