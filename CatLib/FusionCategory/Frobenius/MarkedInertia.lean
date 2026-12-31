/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:40:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedSubcover
public import CatLib.FusionCategory.Frobenius.ValuedDescent

/-! # Inertia on a finite quotient of the geometric group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable {P : ProfiniteGrp.{0}} {p : ℕ} {π : Γ k x →* P}
  {H C : OpenNormalSubgroup P}

def constUnits (k : Type) [Field k] (N : Type) [Field N] [Algebra k N] : Set N :=
  algebraMap k N '' ({0}ᶜ : Set k)

theorem many [Infinite k] : (constUnits k N).Infinite :=
  (finite_singleton _).infinite_compl.image (algebraMap k N).injective.injOn

theorem constants.available (h : constants k W)
    (fix : ∀ c : k, algebraMap k N c ∈ invariants ρ) :
    available ρ W (constUnits k N) := by
  refine ⟨image_subset_iff.mpr (fun c _ => fix c),
    forall_mem_image.mpr (fun _ e => h.val e),?_⟩
  rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ ne
  rw [← map_sub]
  exact h.val (sub_ne_zero.mpr fun e => ne (congrArg _ e))

theorem constants.comap (h : constants k W) (g : Γ k x) :
    constants k (W.comap g.toRingHom) := by
  intro c
  change g (algebraMap k N c) ∈ W
  rw [fixes_scalar]
  exact h c

def motion (π : Γ k x →* P) (C : OpenNormalSubgroup P) : (cut π C).ker →* RingAut N :=
  (action (Base k x)).comp (cut π C).ker.subtype

theorem motion_const (a : k) : algebraMap k N a ∈ invariants (motion π C) :=
  fun g => fixes_scalar g.val a

theorem motion_inv (D : Slice π C) {z : N} (h : z ∈ invariants (motion π C)) : z ∈ D.L :=
  (D.mem _).mpr fun g t => h ⟨g,t⟩

variable [IsGalois (Base k x) N]

theorem motion_local : localOrbit (motion π C) :=
  fun z => (Affine.generic_locally_constant (K := Base k x) z).comp_continuous continuous_subtype_val

theorem motion_compact (a : Tower p π) (C : OpenNormalSubgroup P) :
    CompactSpace (cut π C).ker :=
  isCompact_iff_compactSpace.mp (show IsClosed ((cut π C).ker : Set (Γ k x)) from
    isClosed_eq (cut_cont a C) continuous_const).isCompact

namespace Slice
variable (D : Slice π C) [Infinite k]

theorem inertia_lift (a : Tower p π) (h : constants k W) (g : Γ k x)
    (fix : ∀ z ∈ D.L, z ∈ W → W.valuation (g z - z) < 1) :
    ∃ b ∈ Axis.stabilizing (Base k x) W, D.π b = D.π g := by
  have := motion_compact a C
  let f := residue W
  let t := (residue W).comp (inside W g.toRingHom)
  have m : placed f := residue_placed (RingHom.id _)
  have u : placed t := m.comp _
  have eq (z : W) (b : W.comap g.toRingHom) (e : z.val = b.val)
      (v : z.val ∈ invariants (motion π C)) : f z = t b := by
    apply Eq.symm
    apply sub_eq_zero.mp
    change residue W (inside W g.toRingHom b) - residue W z = 0
    rw [← map_sub,residue_eq_zero_iff,W.valuation_lt_one_iff]
    change W.valuation (g b.val - z.val) < 1
    rw [← e]
    exact fix _ (motion_inv D v) z.2
  obtain ⟨j,l,r⟩ := conjugate_places (h.available motion_const) ((h.comap g).available motion_const)
    many motion_local m u eq
  refine ⟨g * j.val,⟨l,fun z v => ?_⟩,by rw [map_mul,D.lift_ker ((cut_eq _).mp j.2),mul_one]⟩
  let y : W.comap g.toRingHom := ⟨_,(l z).mpr v⟩
  have w : residue W (inside W g.toRingHom y) = residue W ⟨z,v⟩ := r ⟨z,v⟩ y rfl
  rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff,W.valuation_lt_one_iff] at w
  exact w

theorem unram (a : Tower p π) (U : ValuationSubring D.L)
    (h : constants k U) (e : U.valuation D.X = 1) (v : U.valuation (1-D.X) = 1) :
    Distinct D.τ U := by
  have := D.finite
  obtain ⟨W,w⟩ := ValuedDescent.extend_valuation D.i U
  have b : W.comap D.i = U := SetLike.ext w
  subst U
  have c : constants k W := h
  have l : W.valuation x = 1 := (comap_unit _ _).mp e
  have m := (comap_unit _ _).mp v
  rw [map_sub,map_one,D.val_X] at m
  intro z hz
  obtain ⟨g,rfl⟩ := D.act.rangeRestrict_surjective z
  change stationary D.τ (W.comap D.i) (D.π g) at hz
  have u : ManyUnits D.τ (W.comap D.i) := ⟨_,many,h.available D.gal.constants⟩
  obtain ⟨y,r,t⟩ := D.inertia_lift a c g (by
    intro d hd wd
    let q : D.L := ⟨d,hd⟩
    have p := (small_preimage D.i _).mp (u.full hz (show q ∈ W.comap D.i from wd))
    rw [map_sub,D.action_eq] at p
    exact p)
  change D.π g = 1
  rw [← t]
  apply D.lift_ker
  rw [a.tame.kill y ⟨W,c,l,m,r⟩]
  exact C.one_mem

end Slice

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
