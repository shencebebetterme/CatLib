/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:29:23 +08:00
-/
module

public import CatLib.Modular.WZW.AlcoveModule
public import CatLib.Modular.WZW.MinusculeCharacter

/-! # The Weyl character condition for an alcove simple

Use the distinguished highest module for each alcove label to state the
character identity independently of the choice of a finite orbit model.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory QuantumGroup.Lusztig
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ} (a : Weight t k)

section
variable {X Y : t.WeightModules k} [Fintype X.Index] [Fintype Y.Index]

omit [Fintype X.Index] in
private theorem diagonal_one (e : X ≅ Y) (i : X.Index) :
    ∑ j, Y.p.basis.repr (e.hom.val.hom.hom (X.p.basis i)) j *
      X.p.basis.repr (e.inv.val.hom.hom (Y.p.basis j)) i = 1 := by
  have h : e.inv.val.hom.hom (e.hom.val.hom.hom (X.p.basis i)) = X.p.basis i :=
    congrArg (fun f : X ⟶ X => f.val.hom.hom (X.p.basis i)) e.hom_inv_id
  have d := congrArg (fun x => X.p.basis.repr x i) h
  conv_lhs at d => rw [← Y.p.basis.sum_repr (e.hom.val.hom.hom (X.p.basis i))]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self, Finsupp.single_eq_same] at d
  exact d

/-- Isomorphic graded modules have equal sums of every function of a weight,
with multiplicities. The proof takes the diagonal of two mutually inverse
changes of basis and exchanges the order of summation. -/
theorem sum_degree_iso (e : X ≅ Y) {A : Type*} [AddCommMonoid A] [Module ℂ A]
    (c : (Fin t.rank → ℤ) → A) :
    ∑ i, c (X.p.degree i) = ∑ j, c (Y.p.degree j) := by
  have expand {U V : t.WeightModules k} [Fintype U.Index] [Fintype V.Index] (f : U ≅ V) :
      ∑ i, c (U.p.degree i) = ∑ i, ∑ j,
        (V.p.basis.repr (f.hom.val.hom.hom (U.p.basis i)) j *
          U.p.basis.repr (f.inv.val.hom.hom (V.p.basis j)) i) • c (U.p.degree i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, diagonal_one, one_smul]
  rw [expand e, expand e.symm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Iso.symm_hom, Iso.symm_inv]
  by_cases h : Y.p.basis.repr (e.hom.val.hom.hom (X.p.basis i)) j = 0
  · rw [h, zero_mul, mul_zero]
    simp
  rw [WeightModule.preserves e.hom i j h, mul_comm]

end

/-- The finite indexing type of the chosen weight basis. -/
abbrev alcoveFintype : Fintype a.alcoveModule.Index :=
  a.alcoveModule.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ a.alcoveModule.obj.V)

/-- The Weyl formula with cleared denominator for the actual graded simple. -/
def HasAlcoveCharacter : Prop :=
  letI := a.alcoveFintype
  t.HasWeylCharacter k a.alcoveModule.p a

theorem hasAlcoveCharacter_of_iso {Y : t.WeightModules k} [Fintype Y.Index]
    (e : a.alcoveModule ≅ Y) (hy : t.HasWeylCharacter k Y.p a) : a.HasAlcoveCharacter := by
  let := a.alcoveFintype
  exact (sum_degree_iso e (fun x =>
    t.translatedSum (t.dynkinCoordinates.symm x) (vacuum t k).shifted)).trans hy

theorem hasAlcoveCharacter_of_minuscule (ha : a.IsMinuscule) : a.HasAlcoveCharacter := by
  let : Fintype (a.minusculeModule ha).Index := inferInstanceAs (Fintype a.Orbit)
  exact a.hasAlcoveCharacter_of_iso (a.simpleIsoMinuscule a.realizable ha)
    (a.minuscule_hasWeylCharacter ha)

end CatLib.WZW.Weight
