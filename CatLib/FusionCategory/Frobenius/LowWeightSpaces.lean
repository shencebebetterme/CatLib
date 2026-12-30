/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:07:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalRestriction
public import CatLib.FusionCategory.Frobenius.IntervalCocycle
public import Mathlib.GroupTheory.Finiteness

/-! # The two Betti dimensions in the companion argument

Degree zero is the commutant. In degree one take the common kernel of
cyclic restrictions. Finite generation of the group suffices for finite
dimensionality, even if infinitely many restrictions are imposed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion

open Module groupCohomology Boundary TwistQuotient
set_option backward.isDefEq.respectTransparency false

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem finite_cocycles [Group.FG G] (A : Rep.{0} ℂ G) [FiniteDimensional ℂ A] :
    FiniteDimensional ℂ (cocycles₁ A) := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  have := fin.to_subtype
  let f : cocycles₁ A →ₗ[ℂ] (S → A) := {
    toFun b g := b g.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  refine Module.Finite.of_injective f ?_
  intro b c h
  apply Subtype.ext
  funext g
  change b g = c g
  have hg : g ∈ Submonoid.closure S := by rw [gen]; trivial
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact congrFun h ⟨x,hx⟩
  | one => rw [cocycles₁_map_one,cocycles₁_map_one]
  | mul x y _ _ ix iy =>
    rw [(mem_cocycles₁_iff b).mp b.property,(mem_cocycles₁_iff c).mp c.property,ix,iy]

theorem finite_h1 [Group.FG G] (A : Rep.{0} ℂ G) [FiniteDimensional ℂ A] :
    FiniteDimensional ℂ (H1 A) := by
  have := finite_cocycles A
  exact Module.Finite.of_surjective (H1π A).hom (H1π_onto A)

theorem cyclic_kernel_iff (S : Set G) (A : Rep.{0} ℂ G) :
    localKernel A (Subgroup.zpowers '' S) = ⊥ ↔ Parabolic S A := by
  constructor
  · intro h b hb
    have mem : H1π A b ∈ localKernel A (Subgroup.zpowers '' S) := by
      apply (Submodule.mem_iInf _).mpr
      intro L
      apply (Submodule.mem_iInf _).mpr
      rintro ⟨g,hg,rfl⟩
      rw [LinearMap.mem_ker,restrictH1_apply]
      obtain ⟨x,hx⟩ := hb g hg
      have le : Subgroup.zpowers g ≤ fixesNegative b x := Subgroup.zpowers_le.mpr hx.symm
      exact (trivialAlong_iff b _).mp ⟨x,fun y => le y.property⟩
    rw [h] at mem
    exact (Submodule.mem_bot ℂ).mp mem
  intro h
  apply bot_unique
  intro y hy
  obtain ⟨b,rfl⟩ := H1π_onto A y
  apply (Submodule.mem_bot ℂ).mpr
  apply h b
  intro g hg
  have he : restrictH1 A (Subgroup.zpowers g).subtype (H1π A b) = 0 :=
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy _) ⟨g,hg,rfl⟩)
  rw [restrictH1_apply] at he
  obtain ⟨x,hx⟩ := (trivialAlong_iff b _).mpr he
  exact ⟨x,(hx ⟨g,Subgroup.mem_zpowers g⟩).symm⟩

def degreeZero (ρ : Representation ℂ G V) := finrank ℂ (ρ.IntertwiningMap ρ)

def degreeOne (S : Set G) (ρ : Representation ℂ G V) :=
  finrank ℂ (localKernel (Rep.of (ρ.linHom ρ)) (Subgroup.zpowers '' S))

variable [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}

theorem degreeOne_zero [Group.FG G] (S : Set G) :
    degreeOne S ρ = 0 ↔ Parabolic S (Rep.of (ρ.linHom ρ)) := by
  have := finite_h1 (Rep.of (ρ.linHom ρ))
  exact Submodule.finrank_eq_zero.trans (cyclic_kernel_iff S _)

theorem degreeZero_one (h : ρ.IsIrreducible) : degreeZero ρ = 1 :=
  Representation.IsIrreducible.finrank_intertwiningMap_self ρ

omit [FiniteDimensional ℂ V] in
theorem irreducible_of_degreeZero [Nontrivial V] (ss : ρ.IsSemisimpleRepresentation)
    (h : degreeZero ρ = 1) : ρ.IsIrreducible := by
  have ne : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro eq
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    have : v ∈ (⊥ : Subrepresentation ρ) := by rw [eq]; exact Submodule.mem_top
    exact hv this
  refine { exists_pair_ne := ⟨_,_,ne⟩, eq_bot_or_eq_top := ?_ }
  intro U
  obtain ⟨p,hp,he⟩ := Constituent.split ss U
  let X : ρ.IntertwiningMap ρ := ⟨U.toSubmodule.subtype.comp p, fun g =>
    LinearMap.ext fun v => congrArg Subtype.val (he g v)⟩
  have hone : (1 : ρ.IntertwiningMap ρ) ≠ 0 := by
    intro e
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact hv (congrArg (fun u : ρ.IntertwiningMap ρ => u v) e)
  obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one h hone X
  have eq (v : V) : c • v = (p v : V) :=
    congrArg (fun t : ρ.IntertwiningMap ρ => t v) hc
  by_cases hz : c = 0
  · left
    apply bot_unique
    intro v hv
    have e := eq v
    rw [hz,zero_smul,show p v = (⟨v,hv⟩ : U.toSubmodule) from hp ⟨v,hv⟩] at e
    exact e.symm
  right
  apply top_unique
  intro v _
  have mem := (p (c⁻¹ • v)).property
  rw [← eq,smul_inv_smul₀ hz] at mem
  exact mem

end CatLib.Frobenius.External.Companion
