/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:48:40 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GaloisMorita
public import CatLib.FusionCategory.Pointed.Rank

/-! # Homogeneous lifts of simple modules for a central Galois algebra -/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory Limits MonoidalCategory CentralMonObj Bimodule
open scoped CentralMonObj Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    (A : Mon C) [CentralMonObj A.X]
    {G : Type*} [Group G] (ρ : G →* End A) (central : IsCentralAction A ρ)
local notation "R" => RightModules A.X
local notation "D" => Bimod A A
local notation "H" => homogeneousBimod A ρ central
local notation "U" => (toActionModules A A) ⋙ Monad.forget (leftActionMonad (RightModules A.X) A.X)

variable [B : FusionCategory k (Bimod A A)] [(Bimod.forget A (B := A)).Linear k]

theorem simple_lift (g : G) (M : R) [Simple M] : Simple ((H) g M) := by
  let P := (H) g M
  let F := Bimod.forget A (B := A)
  let := RightModules.finiteAbelian k A
  have nz : 𝟙 P ≠ 0 := by
    intro e
    apply id_nonzero M
    apply Monad.Algebra.Hom.ext
    have h := congrArg Bimod.Hom.hom e
    rw [Bimod.id_hom',FusionGrading.bimod_zero_hom] at h
    exact h
  let : Nontrivial (End P) := ⟨1,0,fun h => nz (congrArg End.asHom h)⟩
  apply (B.toIsMultifusionCategory.semisimple P).simple_of_scalar_end k
  refine ⟨(algebraMap k (End P)).injective,fun f => ?_⟩
  let u : M ⟶ M := ⟨f.asHom.hom,f.asHom.right_act_hom.symm⟩
  obtain ⟨r,e⟩ := endomorphism_simple_eq_smul_id k u
  refine ⟨r,End.ext ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  change r • 𝟙 P = f.asHom
  apply Bimod.hom_ext
  change F.map (r • 𝟙 P) = F.map f.asHom
  rw [Functor.map_smul,F.map_id]
  exact congrArg Monad.Algebra.Hom.f e

variable [Fintype G] [IsIso (canonicalMap A ρ)] (sep : IsSeparableAlgebraObject A.X)

include central sep in
theorem rank_lower [Fintype (SimpleClass (Bimod A A))] [Fintype (SimpleClass (RightModules A.X))] :
    Fintype.card G * Fintype.card (SimpleClass (R)) ≤ Fintype.card (SimpleClass (D)) := by
  let f (i : G × SimpleClass (R)) :=
    @SimpleClass.of _ _ _ ((H) i.1 i.2.rep) (simple_lift k A ρ central _ _)
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective f
  rintro ⟨g,i⟩ ⟨h,j⟩ e
  let := simple_lift k A ρ central g i.rep
  let := simple_lift k A ρ central h j.rep
  obtain ⟨u⟩ : Nonempty ((H) g i.rep ≅ (H) h j.rep) := SimpleClass.of_eq_iff.mp e
  let : Mono u.hom.hom := inferInstanceAs (Mono ((Bimod.forget A (B := A)).map u.hom))
  have gh := degree_unique A ρ sep _ (degree_homogeneousBimod A ρ central g i.rep)
    ((degree_homogeneousBimod A ρ central h j.rep).of_mono u.hom)
  have r : i.rep ≅ j.rep := (U).mapIso u
  exact Prod.ext gh (by simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨r⟩)

end CatLib.GaloisAlgebra
