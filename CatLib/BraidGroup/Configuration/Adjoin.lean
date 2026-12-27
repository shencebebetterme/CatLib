/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:45:43 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Fibration

/-! # Adding a strand agrees with inclusion of Artin groups -/

@[expose] public section

open Equiv Function MulOpposite CatLib.ArtinBraid
open Path.Homotopic.Quotient renaming mk → pathClass

namespace CatLib.PlaneConfiguration

noncomputable section

variable {m n : ℕ}

def extend (p : Perm (Fin n)) : Perm (Fin (n+1)) :=
  Equiv.ofBijective (Fin.snoc (fun k => (p k).castSucc) (Fin.last n) : Fin (n+1) → Fin (n+1))
    (Finite.injective_iff_bijective.mp (Fin.snoc_injective_iff.mpr
      ⟨(Fin.castSucc_injective _).comp p.injective,
        fun ⟨k,h⟩ => (Fin.castSucc_lt_last (p k)).ne h⟩))

@[simp] theorem extend_last (p : Perm (Fin n)) : extend p (Fin.last n) = Fin.last n :=
  Fin.snoc_last (α := fun _ => Fin (n+1))  (Fin.last n) (fun k => (p k).castSucc)

@[simp] theorem extend_castSucc (p : Perm (Fin n)) (k : Fin n) :
    extend p k.castSucc = (p k).castSucc :=
  Fin.snoc_castSucc (α := fun _ => Fin (n+1))  (Fin.last n) (fun k => (p k).castSucc) k

theorem adjoinRight_relabel (x : Ordered n) (p : Perm (Fin n)) :
    adjoinRight n (relabel p x) = relabel (extend p) (adjoinRight n x) := by
  apply Subtype.ext
  funext k
  change Fin.snoc (α := fun _ => ℂ) (x.val ∘ p) (rightPoint (x.val ∘ p)) k =
    Fin.snoc (α := fun _ => ℂ) x.val (rightPoint x.val) (extend p k)
  induction k using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last,extend_last,rightPoint,comp_apply]
    rw [Equiv.sum_comp p (fun i => max ((x.val i).re - n) 0)]
  | cast k => simp

theorem adjoinRight_sort (x : Ordered n) :
    sort (adjoinRight n (ordered (sort x))) = sort (adjoinRight n x) := by
  obtain ⟨p,hp⟩ := sort_eq_iff.mp (rfl : sort x = sort x)
  have hx : relabel p (ordered (sort x)) = x := Subtype.ext hp.symm
  exact (sort_relabel _ (extend p)).symm.trans (congrArg sort
    ((adjoinRight_relabel _ p).symm.trans (congrArg (adjoinRight n) hx)))

def adjoin (n : ℕ) : C(Unordered n,Unordered (n+1)) where
  toFun x := sort (adjoinRight n (ordered x))
  continuous_toFun := by
    rw [continuous_coinduced_dom]
    exact (show (fun x => sort (adjoinRight n (ordered x))) ∘ sort =
      sort ∘ (adjoinRight n) from funext adjoinRight_sort).symm ▸
      continuous_sort.comp (adjoinRight n).continuous

theorem adjoin_base (n : ℕ) : adjoin n (base n) = base (n+1) := by
  change sort (adjoinRight n (origin n).val) = _
  rw [adjoinRight_origin]
  exact (origin _).property

theorem rightPoint_rotate (i : Fin m) (t : ℝ) :
    rightPoint (rotate i t) = ((m+1 : ℕ) : ℂ) + 1 := by
  have hz : ∀ k, max ((rotate i t k).re - (m+1 : ℕ)) 0 = 0 := by
    intro k
    apply max_eq_right
    apply sub_nonpos.mpr
    have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    have hk : (k.val : ℝ) + 1 ≤ (m+1 : ℕ) := by exact_mod_cast k.isLt
    unfold rotate
    split_ifs <;> dsimp <;> push_cast at * <;>
      linarith [Real.cos_le_one (Real.pi * t),Real.neg_one_le_cos (Real.pi * t)]
  rw [rightPoint, Finset.sum_eq_zero fun k _ => hz k]
  simp

theorem adjoin_halfTwist (i : Fin m) (t) :
    adjoin (m+1) (halfTwist i t) = halfTwist i.castSucc t := by
  rw [halfTwist_apply,halfTwist_apply,project_eq (rotate_injective i _),
    project_eq (rotate_injective i.castSucc _)]
  refine (adjoinRight_sort _).trans (congrArg sort (Subtype.ext ?_))
  funext k
  change Fin.snoc (α := fun _ => ℂ) (rotate i t) (rightPoint (rotate i t)) k =
    rotate i.castSucc t k
  induction k using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last,rightPoint_rotate]
    simp only [rotate,Fin.ext_iff,Fin.val_last,Fin.val_castSucc,Fin.val_succ]
    split_ifs <;> first | omega | (apply Complex.ext <;> simp)
  | cast k =>
    rw [Fin.snoc_castSucc]
    simp [rotate,Fin.ext_iff]

def adjoinLoops (n : ℕ) : Loops n →* Loops (n+1) :=
  MonoidHom.op (FundamentalGroup.mapOfEq (adjoin n) (adjoin_base n))

theorem adjoinLoops_halfTwist (i : Fin m) :
    adjoinLoops _ (loop (halfTwist i)) = loop (halfTwist i.castSucc) := by
  apply unop_injective
  change FundamentalGroup.mapOfEq _ _ _ = _
  rw [FundamentalGroup.mapOfEq_apply]
  exact CategoryTheory.End.ext (congrArg pathClass (Path.ext (funext (adjoin_halfTwist i))))

theorem adjoinLoops_artinEquiv (a : GroupOn (m+1)) :
    adjoinLoops _ (artinEquiv m a) = artinEquiv (m+1) (GroupOn.inclSucc _ a) := by
  have h : (adjoinLoops _).comp (artinEquiv m).toMonoidHom =
      (artinEquiv (m+1)).toMonoidHom.comp (GroupOn.inclSucc _) := by
    apply GroupOn.hom_ext
    intro i
    change adjoinLoops _ (artinEquiv m (GroupOn.σ i)) =
      artinEquiv _ (GroupOn.inclSucc _ (GroupOn.σ i))
    rw [GroupOn.inclSucc_σ_castSucc m i,artinEquiv_generator,artinEquiv_generator,
      adjoinLoops_halfTwist]
  exact DFunLike.congr_fun h a

theorem adjoinLoops_forget (a : PureLoops n) :
    adjoinLoops _ (forget _ a) = forget _ (adjoinStrand n a) := by
  obtain ⟨p,rfl⟩ := op_surjective a
  apply unop_injective
  change FundamentalGroup.mapOfEq (adjoin n) (adjoin_base n) _ =
    (forget _ (op (FundamentalGroup.mapOfEq (adjoinRight n) (adjoinRight_origin n) p))).unop
  induction p using loop_induction with
  | mk γ =>
    rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
    exact CategoryTheory.End.ext (congrArg pathClass
      (Path.ext (funext fun t => adjoinRight_sort (γ t))))

theorem pureEquiv_adjoin (a : PureLoops (m+1)) :
    pureEquiv (m+1) (adjoinStrand _ a) = Pure.inclSucc _ (pureEquiv m a) := by
  apply Subtype.ext
  apply (artinEquiv _).injective
  change artinEquiv (m+1) (pureEquiv (m+1) (adjoinStrand _ a)) =
    artinEquiv _ (GroupOn.inclSucc _ (pureEquiv m a))
  rw [artinEquiv_pureEquiv,← adjoinLoops_artinEquiv,artinEquiv_pureEquiv,adjoinLoops_forget]

end
end CatLib.PlaneConfiguration
