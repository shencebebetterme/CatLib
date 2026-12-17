/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:09:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordSums

/-! # The direct sum convention of Proposition 6.1

In multiplicative notation the norm of a matrix is the maximum of
the block norms. This holds for every integral choice of splitting.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralNorm
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [Preadditive C] [HasFiniteBiproducts C] {p : PivotalStructure C}
    {Word : C → Prop} {s : WordNormBounds p Word}

/-- A presentation of a sum by a word, with bounded inclusions and projections. -/
structure SumWord (s : WordNormBounds p Word) {m : ℕ} (U : Fin m → C) where
  obj : C
  summand : ∀ i, Word (U i)
  word : Word obj
  iso : obj ≅ ⨁ U
  incl (i : Fin m) : s.size (biproduct.ι U i ≫ iso.inv) ≤ 1
  proj (i : Fin m) : s.size (iso.hom ≫ biproduct.π U i) ≤ 1

namespace SumWord

variable {m n : ℕ} {U : Fin m → C} {V : Fin n → C}
    (a : SumWord s U) (b : SumWord s V)

theorem exists_of_sums (h : s.HasWordSums) (hU : ∀ i, Word (U i)) :
    Nonempty (SumWord s U) := by
  obtain ⟨X,hX,e,hi,hp⟩ := h U hU
  exact ⟨X,hU,hX,e,hi,hp⟩

abbrev ι (i : Fin m) := biproduct.ι U i ≫ a.iso.inv
abbrev π (i : Fin m) := a.iso.hom ≫ biproduct.π U i

theorem total : ∑ i, a.π i ≫ a.ι i = 𝟙 a.obj := by
  simp only [π, ι, Category.assoc]
  simp_rw [← Category.assoc (biproduct.π U _)]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp,
    Iso.hom_inv_id]

theorem blocks (f : a.obj ⟶ b.obj) :
    s.size f = Finset.univ.sup fun i => Finset.univ.sup fun j =>
      s.size (a.ι i ≫ f ≫ b.π j) := by
  apply le_antisymm
  · have e : f = ∑ i, a.π i ≫ (∑ j, (a.ι i ≫ f ≫ b.π j) ≫ b.ι j) := by
      calc
        _ = (∑ i, a.π i ≫ a.ι i) ≫ f ≫ (∑ j, b.π j ≫ b.ι j) := by
          rw [a.total, b.total, Category.id_comp, Category.comp_id]
        _ = _ := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          rw [Finset.sum_comm]
    conv_lhs => rw [e]
    apply s.sum_le a.word b.word
    intro i
    refine (s.comp_le a.word (a.summand i) b.word _ _).trans
      ((mul_le_of_le_one_left bot_le (a.proj i)).trans ?_)
    apply s.sum_le (a.summand i) b.word
    intro j
    refine (s.comp_le (a.summand i) (b.summand j) b.word _ _).trans
      ((mul_le_of_le_one_right bot_le (b.incl j)).trans ?_)
    exact le_trans (Finset.le_sup (f := fun j => s.size (a.ι i ≫ f ≫ b.π j))
      (Finset.mem_univ j)) (Finset.le_sup (f := fun i => Finset.univ.sup fun j =>
        s.size (a.ι i ≫ f ≫ b.π j)) (Finset.mem_univ i))
  · refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
    refine (s.comp_le (a.summand i) a.word (b.summand j) _ _).trans
      ((mul_le_of_le_one_left bot_le (a.incl i)).trans ?_)
    exact (s.comp_le a.word b.word (b.summand j) _ _).trans
      (mul_le_of_le_one_right bot_le (b.proj j))

end SumWord
end CatLib.Frobenius.CentralNorm
