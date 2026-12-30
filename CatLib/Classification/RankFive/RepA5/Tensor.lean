/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:40:28 +08:00
-/
module

public import CatLib.TensorCategory.Functor.Equivalence.Braidability
public import CatLib.Classification.RankFive.RepA5.SmallDegree
public import CatLib.FusionCategory.Center.CentralizingGenerators
public import CatLib.FusionCategory.Dimension.BurnsideSymmetric
public import CatLib.FusionCategory.Grading.PrimePowerCenter

/-! # Tensor rigidity of the icosahedral fusion rules

The dimension-sixty argument of Etingof, Nikshych and Ostrik,
*Weakly group-theoretical and solvable fusion categories*, Theorem 9.12,
specializes here to the character rules of the alternating group A₅.
A central simple of small prime-power dimension forces a nonunit simple
with trivial self-monodromy. Its restriction contains a tensor generator,
so centralizer dominance supplies a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepA5
open CategoryTheory MonoidalCategory FusionTable FusionCenter TensorCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000

local notation "R" => IntegralRule.repA5

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = (R).table)
include h

/-- Every nonunit simple generates under tensor products and subquotients. -/
theorem generator {i : Fin 5} (ne : i ≠ 0) : IsTensorGenerator (e i).rep := by
  let := Fintype.ofEquiv (Fin 5) e
  let D := tensorSerreClosure (fun Y => Y = (e i).rep)
  have closed : IsTensorSubcategory D := tensorSerreClosure_isTensor _
  let S := closed.simpleClasses (k := ℂ)
  have eq : S.property = D := closed.simpleClasses_property
  have hi : S.mem (e i) :=
    (S.simple_rep _).mp (eq ▸ (show D (e i).rep from fun _ _ _ a => a _ rfl))
  change D = ⊤
  rw [← eq,full_of_nonunit h S ne hi,ClosedSimpleClasses.property_top]

/-- In arbitrary tensor realizations, the center contains a nonunit
simple with trivial self-monodromy. -/
theorem central_witness :
    ∃ j : SimpleClass (Center C), j ≠ fusionUnitClass ℂ ∧ Centralizes j.rep j.rep := by
  let := Fintype.ofEquiv (Fin 5) e
  obtain ⟨b,nu,d,sm,eq⟩ := small_central_degree h
  have large := (nontrivial_restriction h b nu).1
  rw [eq] at large
  have gt : 1 < d := by exact_mod_cast large
  obtain ⟨p,n,hp,hn,hd⟩ : ∃ p n : ℕ, p.Prime ∧ 0 < n ∧ d = p^n := by
    rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨2,1,by decide⟩
    · exact ⟨3,1,by decide⟩
    · exact ⟨2,2,by decide⟩
    · exact ⟨5,1,by decide⟩
  rw [hd] at eq
  exact exists_self_centralizing_of_prime_power_simple
    (isMugerNondegenerate_center ℂ) (integral_center (integral h)) hp hn b eq

/-- A symmetry exists for any associator realizing these fusion rules. -/
theorem admits_symmetry : Nonempty (SymmetricCategory C) := by
  let := Fintype.ofEquiv (Fin 5) e
  obtain ⟨b,nu,cen⟩ := central_witness h
  obtain ⟨i,ne,f,nz⟩ := (nontrivial_restriction h b nu).2
  let := mono_of_nonzero_from_simple nz
  obtain ⟨br⟩ := (generator h ne).braiding_of_centralizes (k := ℂ) (X := b.rep) (Y := b.rep) f f cen
  exact ⟨{ br with symmetry := symmetric h }⟩

/-- Tensor recognition with no chosen braiding or pivotal structure. -/
theorem tensor_normal_form : IsTensorEquivalent ℂ C (FDRep ℂ (R).group) :=
  IsTensorEquivalent.of_braided_normal_form ((admits_symmetry h).map fun s => s.toBraidedCategory)
    (braided_normal_form h)

end CatLib.RankFive.RepA5
