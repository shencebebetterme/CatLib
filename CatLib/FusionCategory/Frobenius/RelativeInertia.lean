/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 03:46:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LeadingRestriction
public import CatLib.FusionCategory.Frobenius.TameKernel
public import CatLib.FusionCategory.Frobenius.PowerQuotientWeights

/-! # Residues modulo the cohomology of a larger open set

When removing divisors, a Frobenius eigenvector modulo inflated
classes still gives an eigenvector on any nonzero residue. Use the
degree of the point at which the loop is tested.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap adicCocycles
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000


variable {A B Q U V : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group Q] [TopologicalSpace Q] [Group U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V]
  {j : B →* A} {k : Q →* U} {s : B →* Q} {t : A →* U} {ρ : Representation ℂ U V}
  {D : Set B} {q p ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

namespace FrobeniusMap

variable (F : FrobeniusMap j k s t)

include F in
theorem geom_range : (t.comp j).range = k.range := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨s x,(F.commute x).symm⟩
  rintro ⟨u,rfl⟩
  obtain ⟨x,rfl⟩ := F.surj u
  exact ⟨x,F.commute x⟩

theorem vanishing {z : adicCocycles κ.toRingHom (pull (pull ρ t) j)}
    (e : mkClass _ _ z ∈ range ((F.restriction ρ).first κ.toRingHom)) {x : B} (h : s x = 1) :
    eval x z = 0 := by
  obtain ⟨v,hv⟩ := e
  obtain ⟨w,rfl⟩ := adicCocycles.onto v
  rw [CoefficientMap.first_class] at hv
  obtain ⟨b,hb⟩ := representatives hv.symm
  have l : pull (pull ρ t) j x = 1 := by
    change ρ (t (j x)) = 1
    rw [F.commute,h,map_one,map_one]
  rw [hb,l,End.one_apply,sub_self,add_zero,CoefficientMap.eval_cocycle,h,eval_one,map_zero]

variable [CompactSpace B] [T2Space Q]

omit [TopologicalSpace A] [TopologicalSpace U] in
private theorem descends (c : Continuous s) (d : Function.Surjective s)
    (h : TameKernel p s D) (hp : ℓ.Coprime p)
    {β : Representation ℂ Q V} {α : Representation ℂ B V} (e : α = pull β s)
    (z : adicCocycles κ.toRingHom α) (u : ∀ x ∈ D, eval x z = 0) :
    ∃ w : adicCocycles κ.toRingHom β, ∀ g, eval (s g) w = eval g z := by
  subst α
  exact descend s c d z (h.vanish hp z u)

theorem mem_range_of_residues (h : TameKernel p s D) (hp : ℓ.Coprime p)
    (z : adicCocycles κ.toRingHom (pull (pull ρ t) j))
    (u : ∀ x ∈ D, eval x z = 0) :
    mkClass _ _ z ∈ range ((F.restriction ρ).first κ.toRingHom) := by
  obtain ⟨w,e⟩ := descends F.geom F.surj h hp (F.agrees ρ) z u
  refine ⟨mkClass _ _ w,?_⟩
  rw [CoefficientMap.first_class]
  exact congrArg (mkClass _ _) (adicCocycles.ext e)

variable [T2Space A] [IsTopologicalGroup A]

omit [T2Space Q] in
theorem residue_eigenvector (c : PlaceContinuous κ.toRingHom ρ) {u : A} {l : ℂ}
    {z : adicCocycles κ.toRingHom (pull (pull ρ t) j)}
    (h : (F.source.coefficients (pull ρ t)).h1 (κ := κ.toRingHom)
        ((F.cont c).comp F.source.continuous) u (mkClass _ _ z) - l • mkClass _ _ z ∈
          range ((F.restriction ρ).first κ.toRingHom))
    {x : B} (m : s x = 1) (e : F.source.action u x = x ^ q) (ne : eval x z ≠ 0) :
    End.HasEigenvector (ρ (t u)) ((q : ℂ) * l) (eval x z) := by
  rw [CoefficientAction.h1_class,← map_smul,← map_sub (mkClass _ _)] at h
  have a := F.vanishing h (x := F.source.action u x) (by rw [e,map_pow,m,one_pow])
  have l : pull (pull ρ t) j x = 1 := by
    change ρ (t (j x)) = 1
    rw [F.commute,m,map_one,map_one]
  rw [map_sub,sub_eq_zero,CoefficientAction.z1_apply,NormalInclusion.coefficients_act,
    ← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,map_smul,e,eval_pow_fixed z l,
    smul_smul,mul_comm] at a
  exact ⟨End.mem_eigenspace_iff.mpr a,ne⟩

end FrobeniusMap

end CatLib.Frobenius.External.Companion
