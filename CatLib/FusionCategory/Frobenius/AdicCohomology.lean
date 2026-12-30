/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 19:13:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CoverComparison
public import CatLib.FusionCategory.Frobenius.ReductionDescent

/-! # Comparing the first cohomology spaces

Restriction identifies continuous first cohomology on the geometric
group of the special fiber with the kernel of all the cyclic restrictions
on the discrete group. This comparison uses prime-to-characteristic
covers and requires no restriction on the residual image of the
coefficient system.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module groupCohomology
set_option backward.isDefEq.respectTransparency false

variable {G B V : Type} [Group G] [Group B] [TopologicalSpace B]
  [AddCommGroup V] [Module ℂ V] {L : Type} [NormedField L] {κ : ℂ →+* L}
  {α : Representation ℂ B V} {S : Set G} {r : ℕ}

def adicCocycles (κ : ℂ →+* L) (α : Representation ℂ B V) :
    Submodule ℂ (cocycles₁ (Rep.of α)) where
  carrier := {b | PlaceContinuous κ (fun x => (b x : V))}
  zero_mem' := PlaceContinuous.const 0
  add_mem' {b d} cb cd := PlaceContinuous.add (u := fun x => (b x : V))
    (v := fun x => (d x : V)) cb cd
  smul_mem' r b cb := PlaceContinuous.map (u := fun x => (b x : V)) cb
    (r • (LinearMap.id : End ℂ V))

/-- Continuous degree one classes, viewed inside abstract cohomology.
Every coboundary is continuous for a continuous action. -/
def adicH1 (κ : ℂ →+* L) (α : Representation ℂ B V) :
    Submodule ℂ (H1 (Rep.of α)) :=
  (adicCocycles κ α).map (H1π (Rep.of α)).hom

def adicRestriction (κ : ℂ →+* L) (α : Representation ℂ B V) (i : G →* B) :
    adicH1 κ α →ₗ[ℂ] H1 (Rep.of (pull α i)) :=
  (restrictH1 (Rep.of α) i).comp (adicH1 κ α).subtype

theorem adicRestriction_injective {i : G →* B} (c : PlaceContinuous κ α)
    (d : DenseRange i) : Function.Injective (adicRestriction κ α i) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨_,b,cb,rfl⟩ h
  change restrictH1 (Rep.of α) i (H1π (Rep.of α) b) = 0 at h
  rw [restrictH1_apply] at h
  obtain ⟨w,hw⟩ := (Boundary.trivialAlong_iff b i).mpr h
  apply Subtype.ext
  apply (H1π_eq_zero_iff b).mpr
  exact ⟨w,funext (((c.map (LinearMap.applyₗ (w : V))).sub (.const w)).dense_ext
    (v := fun x => (b x : V)) cb d hw)⟩

private theorem local_iff {π : Representation ℂ G V}
    (b : cocycles₁ (Rep.of π)) : H1π (Rep.of π) b ∈
      localKernel (Rep.of π) (Subgroup.zpowers '' S) ↔
    ∀ g ∈ S, ∃ w : V, b g = π g w - w := by
  constructor
  · intro h g hg
    have e := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h (Subgroup.zpowers g))
      (show Subgroup.zpowers g ∈ Subgroup.zpowers '' S from ⟨g,hg,rfl⟩)
    rw [LinearMap.mem_ker,restrictH1_apply] at e
    obtain ⟨w,hw⟩ := (Boundary.trivialAlong_iff b _).mpr e
    exact ⟨w,(hw ⟨g,Subgroup.mem_zpowers g⟩).symm⟩
  intro h
  apply (Submodule.mem_iInf _).mpr
  intro K
  apply (Submodule.mem_iInf _).mpr
  rintro ⟨g,hg,rfl⟩
  rw [LinearMap.mem_ker,restrictH1_apply]
  obtain ⟨w,hw⟩ := h g hg
  have le : Subgroup.zpowers g ≤ TwistQuotient.fixesNegative b w :=
    Subgroup.zpowers_le.mpr hw.symm
  exact (Boundary.trivialAlong_iff b _).mp ⟨w,fun y => le y.property⟩

theorem adicRestriction_le (κ : ℂ →+* L) (α : Representation ℂ B V)
    (hr : 0 < r) {i : G →* B} (pow : ∀ g ∈ S, i (g^r) = 1) :
    LinearMap.range (adicRestriction κ α i) ≤
      localKernel (Rep.of (pull α i)) (Subgroup.zpowers '' S) := by
  rintro _ ⟨⟨_,b,_,rfl⟩,rfl⟩
  change restrictH1 (Rep.of α) i (H1π (Rep.of α) b) ∈ _
  rw [restrictH1_apply]
  apply (local_iff (π := pull α i) _).mpr
  intro g hg
  apply AffineTriangle.exact_at (Rep.of (pull α i)) hr (Boundary.restrict b i) g
  change b (i (g^r)) = 0
  rw [pow g hg,cocycles₁_map_one]

/-- Hom spaces are unchanged on passing to a dense subgroup. -/
def intertwiningEquiv {W : Type} [AddCommGroup W] [Module ℂ W]
    {β : Representation ℂ B W} {i : G →* B} (d : DenseRange i)
    (c : PlaceContinuous κ α) (t : PlaceContinuous κ β) :
    α.IntertwiningMap β ≃ₗ[ℂ] (pull α i).IntertwiningMap (pull β i) where
  toFun f := ⟨f.toLinearMap,fun g => f.isIntertwining' (i g)⟩
  invFun f := ⟨f.toLinearMap,fun a => LinearMap.ext fun v =>
    ((c.map (LinearMap.applyₗ v)).map f.toLinearMap).dense_ext
      (t.map (LinearMap.applyₗ (f v))) d (fun g => LinearMap.congr_fun (f.isIntertwining' g) v) a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem degreeZero_dense {i : G →* B} (d : DenseRange i) (c : PlaceContinuous κ α) :
    degreeZero α = degreeZero (pull α i) :=
  (intertwiningEquiv d c c).finrank_eq

variable [Group.FG G] [FiniteDimensional ℂ V] [T2Space B]
  {p q : ℕ} [Fact p.Prime] {ι : ℂ ≃+* PadicAlgCl p} {s : geometric S r →* B}

theorem OnCovers.range (h : OnCovers q s) (u : Comparison q s) (hq : p.Coprime q)
    (hr : 0 < r) (c : PlaceContinuous ι.toRingHom α) :
    LinearMap.range (adicRestriction ι.toRingHom α (s.comp (project S r))) =
      localKernel (Rep.of (pull α (s.comp (project S r)))) (Subgroup.zpowers '' S) := by
  apply le_antisymm (adicRestriction_le _ _ hr ?_)
  · intro y hy
    obtain ⟨b,rfl⟩ := H1π_onto _ y
    have z := (local_iff b).mp hy
    obtain ⟨B',cb,eb⟩ := extend_parabolic (τ := pull α s) (c.comp u.cont) b z
    obtain ⟨a,ca,ea⟩ := h.cocycle u hq c B' cb
    refine ⟨⟨_,a,ca,rfl⟩,?_⟩
    change restrictH1 (Rep.of α) _ (H1π (Rep.of α) a) = _
    rw [restrictH1_apply]
    apply congrArg (H1π _).hom
    exact Subtype.ext (funext fun g => (ea _).trans (eb g))
  intro g hg
  rw [MonoidHom.comp_apply,project_power S r hg,map_one]

/-- The continuous-to-parabolic comparison map is a linear isomorphism. -/
def OnCovers.h1Equiv (h : OnCovers q s) (u : Comparison q s) (hq : p.Coprime q)
    (hr : 0 < r) (c : PlaceContinuous ι.toRingHom α) :
    adicH1 ι.toRingHom α ≃ₗ[ℂ]
      localKernel (Rep.of (pull α (s.comp (project S r)))) (Subgroup.zpowers '' S) :=
  (LinearEquiv.ofInjective _ (adicRestriction_injective c u.dense)).trans
    (LinearEquiv.ofEq _ _ (h.range u hq hr c))

theorem OnCovers.h1 [ContinuousInv B] (h : OnCovers q s) (u : Comparison q s)
    (hq : p.Coprime q) (hr : 0 < r) (c : PlaceContinuous ι.toRingHom α) :
    finrank ℂ (adicH1 ι.toRingHom (α.linHom α)) =
      degreeOne S (pull α (s.comp (project S r))) := by
  unfold degreeOne
  rw [pull_linHom]
  exact (h.h1Equiv u hq hr c.linHom).finrank_eq

end CatLib.Frobenius.External.Companion
