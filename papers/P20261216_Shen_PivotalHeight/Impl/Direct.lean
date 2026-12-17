/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:10:05 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.PointedBounds
public import CatLib.FusionCategory.ModularHeight.IsingCharacter
public import CatLib.FusionCategory.ModularHeight.SpinBound
public import CatLib.FusionCategory.ModularHeight.SubalgebraGram

/-! # Proposition 10.3. The sharp direct Ising bound -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory MonoidalCategory Limits ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open FusionCenter TensorIdentityAut
set_option maxHeartbeats 1900000

variable {M : Witt.Model ℂ} {R : M.C} [MonObj R]
  {e : Fin 3 ≃ SimpleClass (LocalModules R)}

/-- Only the branch data of the Ising factors that enter the computation.
The three scalars on the glued summands refer to the original ambient twists. -/
structure Direct (B : Blocks e) where
  h : IsConnectedEtaleAlgebraObject ℂ R
  r : RibbonStructure M.C
  positive : PositiveRibbon r
  left : ∀ i, Module.finrank ℂ (B.H i ⟶ B.H i) = 2
  q : Fin 3 → ℂ
  inj : Function.Injective q
  twist : ∀ i, r.θ.hom.app (branch e i) = q i • 𝟙 (branch e i)
  unit : letI := LocalModules.braidedFusion ℂ R h
         e 0 = fusionUnitClass ℂ
  spin : letI := LocalModules.braidedFusion ℂ R h
         (e 1).rep ⊗ (e 2).rep ≅ (e 2).rep
  fermion : letI := LocalModules.braidedFusion ℂ R h
            ∃ w : (Skeleton (LocalModules R))ˣ, w.val = toSkeleton (e 1).rep ∧ orderOf w = 2
  signs : ∀ i, B.r.θ.hom.app (B.prod.F.obj (B.H i) ⊗ B.prod.G.obj (branch e i)) =
    (if i = 2 then (-1:ℂ) else 1) • 𝟙 (B.prod.F.obj (B.H i) ⊗ B.prod.G.obj (branch e i))

variable {B : Blocks e}

theorem Direct.matches (G : Direct B) :
    letI := LocalModules.braidedFusion ℂ R G.h
    letI := (LocalModules.braidedFusion ℂ R G.h).rigid
    ∀ w : (Skeleton (LocalModules R))ˣ, orderOf w = 2 → B.Matches G.h w := by
  let := LocalModules.braidedFusion ℂ R G.h
  let := (LocalModules.braidedFusion ℂ R G.h).rigid
  intro w hw i
  rw [G.signs,ising_character (LocalModules.nondegenerate ℂ R G.h M.nd) e G.unit G.spin w hw]
  split <;> simp

theorem four_of_square {G : Type*} [Group G] (g : G) (h : orderOf (g ^ 2) = 2) :
    orderOf g = 4 := by
  have d : orderOf g ∣ 2 ^ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [show (2:ℕ) ^ 2 = 2 * 2 by decide,pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp h.dvd)
  obtain ⟨i,hi,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  have nd : ¬ orderOf g ∣ 2 := fun dv => by
    rw [orderOf_dvd_iff_pow_eq_one.mp dv,orderOf_one] at h
    contradiction
  interval_cases i <;> simp_all

/-- Proposition 10.3. No hypothesis about Gram matrices or intermediate
algebras is needed. The argument constructs the intermediate order-two
algebra and compares its two modules via sequential condensation. -/
theorem proposition_10_3 (G : Direct B) :
    B.boundary.rank = 6 * Module.finrank ℂ (R ⟶ R) ∧ B.Lifts (branch e 1) ∧
    (∀ n : ℕ, 0 < n → B.boundary.height = n →
      max 4 (2 ^ n) ≤ Module.finrank ℂ (R ⟶ R)) := by
  let := LocalModules.braidedFusion ℂ R G.h
  let := (LocalModules.braidedFusion ℂ R G.h).rigid
  obtain ⟨w,hw,o⟩ := G.fermion
  have sq : w ^ 2 = 1 := o ▸ pow_orderOf_eq_one w
  have tw := G.matches w o
  obtain ⟨S,comm,nz,_⟩ := exists_branchGram M.nd R G.h G.positive e 0 G.unit
  have sep i j ne := hom_zero_of_scalar_ne G.r.θ.hom (G.twist i) (G.twist j) (G.inj.ne ne)
  let v := Blocks.vacuumIso G.h 0 G.unit
  let a : branch e 0 ≅ R := (LocalModules.forget R).mapIso v
  have norm i := (norm_eq_of_separate (branch e) 0 S comm nz sep i).trans
    (Linear.homCongr ℂ a a).finrank_eq
  have lifts := B.lifts_of_label G.h w 1 hw sq tw
  refine ⟨B.direct_rank _ G.left sep norm, lifts, fun n pos ht => ?_⟩
  have lb := (B.bounds G.h w sq tw).2.1 n ht
  refine max_le ?_ lb
  by_contra! small
  have hn : n = 1 := by
    by_contra ne
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
    omega
  subst n
  obtain ⟨p,hp⟩ := (pivotalHeight_min_order B.boundary.C ht).1
  obtain ⟨E,orders⟩ := lifts
  let g := (E p).val
  have ord : orderOf g = 4 := four_of_square g ((orders p).symm.trans hp)
  have occ : Occurs g (branch e 1) := (E p).property
  have inv : IsTensorInvertible (e 1).rep := (isTensorInvertible_iff_isUnit _).mpr
    (hw ▸ w.isUnit)
  obtain ⟨fixed⟩ := spin_iso R G.h (e 1).rep (e 2).rep g inv occ G.spin
  let iso := (LocalModules.forget R).mapIso
    ((fromSkeleton _).mapIso (eqToIso hw) ≪≫ fromSkeletonToSkeletonIso _)
  have square := occurs_square_pow R G.h w sq g ((Blocks.occurs_iso (M := M) g iso).mpr occ) 1
  rw [pow_one] at square
  exact small.not_ge (four_le R G.h (fun i => (e i).rep) g ord square fixed
    ((IsLocalModule R).ι.mapIso v) (norm 2) sep (subalgebraGram M.nd R G.h G.positive e G.unit))

theorem Direct.minimal (G : Direct B) (ht : B.boundary.height = 1) : 24 ≤ B.boundary.rank := by
  obtain ⟨rank,_,bound⟩ := proposition_10_3 G
  have h := bound 1 one_pos (by simpa using ht)
  omega

theorem Direct.below_48 (G : Direct B) :
    (B.boundary.height = ⊤ ∧ B.boundary.rank < 48) ↔
      (2 ≤ Module.finrank ℂ (R ⟶ R) ∧ Module.finrank ℂ (R ⟶ R) ≤ 7 ∧
       ∀ g : (Skeleton M.C)ˣ, ¬ Occurs g (branch e 1)) := by
  obtain ⟨rank,⟨E,_⟩,_⟩ := proposition_10_3 G
  constructor
  · rintro ⟨top,lt⟩
    let := LocalModules.braidedFusion ℂ R G.h
    let := (LocalModules.braidedFusion ℂ R G.h).rigid
    obtain ⟨w,_,o⟩ := G.fermion
    have l := (B.bounds G.h w (o ▸ pow_orderOf_eq_one w) (G.matches w o)).2.2.2 top
    exact ⟨l,by omega,fun g occ => (pivotalHeight_eq_top_iff _).mp top ⟨E.symm ⟨g,occ⟩⟩⟩
  rintro ⟨_,le,none⟩
  exact ⟨(pivotalHeight_eq_top_iff _).mpr (fun ⟨p⟩ => none _ (E p).property),by omega⟩

end CatLib.PivotalHeight
