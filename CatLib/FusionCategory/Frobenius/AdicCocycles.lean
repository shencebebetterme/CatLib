/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:35:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PlaceOperators
public import CatLib.FusionCategory.Frobenius.ProfiniteExtension
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-! # Extending discrete cocycles to the profinite completion

A cocycle on a finitely generated group with bounded action is bounded
at a nonarchimedean place. Indeed its values are sums of translates
of the values on generators, and the ultrametric inequality makes
the length of the word irrelevant. Homogenizing the affine action
reduces extension of a cocycle to extension of a linear representation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module groupCohomology

variable {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
  {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p

theorem bounded_cocycle [Group.FG G] {κ : ℂ →+* K} {σ : Representation ℂ G W}
    (h : PlaceBounded κ σ) (b : cocycles₁ (Rep.of σ)) :
    PlaceBounded κ (fun g => (b g : W)) := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  let := fin.to_subtype
  intro f
  choose C hC using fun s : S => h (f.comp (LinearMap.applyₗ (b s : W)))
  obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
  suffices ∀ g a, ‖κ (f (σ a (b g)))‖ ≤ max D 0 from
    ⟨max D 0,fun g => by simpa only [map_one,End.one_apply] using this g 1⟩
  intro g
  have hg : g ∈ Submonoid.closure S := gen.symm ▸ Submonoid.mem_top _
  induction hg using Submonoid.closure_induction with
  | mem s hs =>
    exact fun a => (hC ⟨s,hs⟩ a).trans
      ((hD (Set.mem_range_self (⟨s,hs⟩ : S))).trans (le_max_left _ _))
  | one =>
    intro a
    rw [cocycles₁_map_one,map_zero,map_zero,map_zero,norm_zero]
    exact le_max_right _ _
  | mul g k _ _ hg hk =>
    intro a
    have e : (b (g*k) : W) = σ g (b k) + b g := (mem_cocycles₁_iff b).mp b.2 g k
    rw [e,map_add,map_add,map_add]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    exact max_le (by simpa only [map_mul,End.mul_apply] using hk (a*g)) (hg a)

variable {σ : Representation ℂ G W}

def affine (b : cocycles₁ (Rep.of σ)) : Representation ℂ G (W × ℂ) where
  toFun g := (((σ g).comp (LinearMap.fst ℂ W ℂ)) +
    (LinearMap.snd ℂ W ℂ).smulRight (b g : W)).prod (LinearMap.snd ℂ W ℂ)
  map_one' := by
    apply LinearMap.ext
    rintro ⟨w,c⟩
    change (σ 1 w + c • (b 1 : W),c) = (w,c)
    rw [map_one,End.one_apply,cocycles₁_map_one,smul_zero,add_zero]
  map_mul' g k := by
    apply LinearMap.ext
    rintro ⟨w,c⟩
    change (σ (g*k) w + c • (b (g*k) : W),c) =
      (σ g (σ k w + c • (b k : W)) + c • (b g : W),c)
    have e : (b (g*k) : W) = σ g (b k) + b g := (mem_cocycles₁_iff b).mp b.2 g k
    rw [e,map_mul,End.mul_apply,map_add,map_smul,smul_add,add_assoc]

variable [FiniteDimensional ℂ W]

theorem affine_bounded [Group.FG G] {κ : ℂ →+* K} (h : PlaceBounded κ σ)
    (b : cocycles₁ (Rep.of σ)) : PlaceBounded κ (affine b) := by
  have hb := bounded_cocycle h b
  apply PlaceBounded.operator
  rintro ⟨w,c⟩
  have h₁ := (h.map (LinearMap.applyₗ w)).add (hb.map (c • LinearMap.id))
  have h₂ := (h₁.map (LinearMap.inl ℂ W ℂ)).add (.const (0,c))
  simpa only [LinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using! h₂

theorem extend_cocycle [Group.FG G] {κ : ℂ ≃+* K}
    {τ : Representation ℂ (completion G) W} (c : PlaceContinuous κ.toRingHom τ)
    (b : cocycles₁ (Rep.of (pull τ (incl G)))) :
    ∃ B : cocycles₁ (Rep.of τ), PlaceContinuous κ.toRingHom (fun a => (B a : W)) ∧
      ∀ g, B (incl G g) = b g := by
  have hb := affine_bounded (σ := pull τ (incl G)) (c.bounded.comp (incl G)) b
  obtain ⟨F,hF,e⟩ := extend_bounded κ _ hb
  let B (a : completion G) := (F a (0,1)).1
  have cc : PlaceContinuous κ.toRingHom B :=
    (show PlaceContinuous κ.toRingHom F from hF).map
      ((LinearMap.fst ℂ W ℂ).comp (LinearMap.applyₗ (0,1)))
  have ev (g : G) : B (incl G g) = b g := by
    change (pull F (incl G) g (0,1)).1 = _
    rw [e]
    change pull τ (incl G) g 0 + (1 : ℂ) • (b g : W) = b g
    rw [map_zero,one_smul,zero_add]
  refine ⟨⟨B,(mem_cocycles₁_iff _).mpr ?_⟩,cc,ev⟩
  have hh := (cc.comp (continuous_fst.mul continuous_snd)).dense_ext
    (((c.comp continuous_fst).apply (cc.comp continuous_snd)).add (cc.comp continuous_fst))
    ((incl_dense G).prodMap (incl_dense G))
  have val (z : G × G) : B (incl G z.1 * incl G z.2) =
      τ (incl G z.1) (B (incl G z.2)) + B (incl G z.1) := by
    rw [← map_mul,ev,ev,ev]
    exact (mem_cocycles₁_iff b).mp b.2 _ _
  exact fun a d => hh val (a,d)

end CatLib.Frobenius.External.Companion
