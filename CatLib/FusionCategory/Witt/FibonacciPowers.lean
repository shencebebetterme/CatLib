/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:05:41 +08:00
-/
module

public import CatLib.FusionCategory.Witt.FibonacciFactor
public import CatLib.FusionCategory.Witt.MinimalDimension
public import CatLib.FusionCategory.Witt.TensorList

/-! # Anisotropic Fibonacci words and infinite order

A word containing no two mutually reverse Fibonacci factors is completely
anisotropic. In particular the powers of any nonpointed rank-two class
are distinct and have minimal representatives of strictly increasing
global Perron dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory
open scoped goldenRatio
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X Y Z : Model ℂ}

/-- Both Galois forms, with either orientation, are completely anisotropic. -/
theorem fibonacci_anisotropic (N : Fibonacci.Numbering X.C) :
    IsCompletelyAnisotropic ℂ X.C :=
  anisotropic_of_lt_four (X:=X) (by rw [N.globalFPDim_real]; linarith [Real.goldenRatio_lt_two])

theorem fibonacci_eq_iff (N : Fibonacci.Numbering X.C) (M : Fibonacci.Numbering Y.C) :
    classOf X = classOf Y ↔ TensorCategory.IsBraidedEquivalent ℂ X.C Y.C := by
  rw [TensorCategory.isBraidedEquivalent_iff_nonempty]
  exact ⟨fun h => anisotropic_unique h (fibonacci_anisotropic (X:=X) N)
    (fibonacci_anisotropic (X:=Y) M),fun ⟨e⟩ => of_equivalence e⟩

theorem fibonacci_ne_neg (N : Fibonacci.Numbering X.C) : classOf X ≠ -classOf X := by
  intro h
  have t := (fibonacci_eq_iff (X:=X) (Y:=X.reverse) N N).mp
    (h.trans (reverse_class X).symm)
  exact Fibonacci.not_braided_reverse N.rank N.nonpointed t

namespace FibonacciProduct
variable {L : List (Model ℂ)}

/-- Every letter has the rank-two nonpointed fusion rule. -/
def Letters (L : List (Model ℂ)) : Prop :=
  ∀ X ∈ L, Nonempty (Fibonacci.Numbering X.C)

/-- No two letters have mutually reverse braided structures. -/
def Reduced (L : List (Model ℂ)) : Prop :=
  ∀ X ∈ L, ∀ Y ∈ L, classOf X ≠ -classOf Y

private theorem dim_nonunit (N : Fibonacci.Numbering X.C)
    (V : X.C) [Simple V] (ne : ¬ Nonempty (V ≅ 𝟙_ X.C)) : fusionFPDim ℂ V = φ := by
  let : Simple (𝟙_ X.C) := FusionCategory.simpleUnit ℂ
  have e := N.generator_eq (i:=SimpleClass.of V) (mt SimpleClass.of_eq_iff.mp ne)
  rw [← fusionFPDim_iso ℂ (SimpleClass.repOfIso V),← e,N.generatorFPDim]

theorem support_single (m : X ∈ L) (N : Fibonacci.Numbering X.C) : Support L X := by
  intro V s n
  exact ⟨(dim_nonunit (X:=X) N V n).ge,fun _ =>
    ⟨X,m,LinearBraidedEmbedding.id ℂ X.C,V,s,⟨Iso.refl _⟩⟩⟩

/-- If a new rank-two factor obstructs anisotropy, its generator coincides
in the condensed category with a simple of dimension φ. The location
theorem produces a single old factor with the inverse braiding. -/
theorem step (p : Product X Y Z) (letters : Letters L) (red : Reduced L)
    (sx : Support L X) (ax : IsCompletelyAnisotropic ℂ X.C) (my : Y ∈ L) :
    IsCompletelyAnisotropic ℂ Z.C := by
  obtain ⟨M⟩ := letters Y my
  apply p.anisotropic_of_disjoint ax (fibonacci_anisotropic (X:=Y) M)
  intro B c b F brF addF linF G brG addG linG ff gg comm V W sV sW e
  by_contra nv
  let f := F ⋙ Center.forget B
  let g := G ⋙ Center.forget B
  have nw : ¬ Nonempty (W ≅ 𝟙_ Y.C) := by
    rintro ⟨w⟩
    exact nv ⟨ff.preimageIso (e ≪≫ g.mapIso w ≪≫ (Functor.Monoidal.εIso g).symm ≪≫
      Functor.Monoidal.εIso f)⟩
  have d : fusionFPDim ℂ V = φ := by
    rw [← dim_map f V,fusionFPDim_iso ℂ (show f.obj V ≅ g.obj W from e),
      dim_map,dim_nonunit (X:=Y) M W nw]
  obtain ⟨U,mu,E,T,s,⟨i⟩⟩ := (sx V sV nv).2 d
  obtain ⟨N⟩ := letters U mu
  have nt : ¬ Nonempty (T ≅ 𝟙_ U.C) := by
    rintro ⟨t⟩
    exact nv ⟨i.symm ≪≫ E.F.mapIso t ≪≫ (Functor.Monoidal.εIso E.F).symm⟩
  obtain ⟨a⟩ := FusionCenter.equivalent_of_common_simple ℂ (E.F ⋙ F) G
    (E.ff.comp ff) gg (fun A => comm (E.F.obj A)) N.rank M.rank T W nt (f.mapIso i ≪≫ e)
  exact red U mu Y my ((of_equivalence (X:=U) (Y:=Y.reverse) a).trans (reverse_class Y))

private theorem induction_aux (letters : Letters L) (red : Reduced L)
    (T : List (Model ℂ)) (sub : T ⊆ L) :
    Support L (Model.tensorList T) ∧ IsCompletelyAnisotropic ℂ (Model.tensorList T).C := by
  induction T with
  | nil =>
    have d : fusionGlobalFPDim (C:=(Model.tensorList ([] : List (Model ℂ))).C) ℂ = 1 :=
      Model.tensorList_dim []
    exact ⟨support_unit d,anisotropic_of_lt_four (X:=Model.tensorList []) (d.trans_lt (by norm_num))⟩
  | cons Y T ih =>
    have my := sub List.mem_cons_self
    obtain ⟨M⟩ := letters Y my
    obtain ⟨s,a⟩ := ih fun _ h => sub (List.mem_cons_of_mem _ h)
    let p := (Model.tensorList T).tensorProduct Y
    exact ⟨s.product (support_single my M) p,step p letters red s a my⟩

theorem anisotropic (letters : Letters L) (red : Reduced L) :
    IsCompletelyAnisotropic ℂ (Model.tensorList L).C :=
  (induction_aux letters red L (List.Subset.refl _)).2

theorem dimension (letters : Letters L) :
    fusionGlobalFPDim (C:=(Model.tensorList L).C) ℂ = (2 + φ) ^ L.length := by
  rw [Model.tensorList_dim]
  induction L with
  | nil => simp
  | cons X L ih =>
    obtain ⟨N⟩ := letters X List.mem_cons_self
    rw [List.map_cons,List.prod_cons,N.globalFPDim_real,
      ih (fun _ h => letters _ (List.mem_cons_of_mem _ h)),List.length_cons,pow_succ']

theorem sum_eq_zero_iff (letters : Letters L) (red : Reduced L) :
    (L.map classOf).sum = 0 ↔ L = [] := by
  rw [← Model.tensorList_class,class_eq_zero_of_anisotropic_iff (anisotropic letters red),
    dimension letters]
  have h : 1 < 2 + φ := by linarith [Real.goldenRatio_pos]
  constructor
  · intro e
    by_contra ne
    exact (one_lt_pow₀ h (List.length_pos_iff.mpr ne).ne').ne' e
  rintro rfl
  simp

private theorem perm_pair (mx : X ∈ L) (my : Y ∈ L) (ne : X ≠ Y) :
    ∃ T, L.Perm (X :: Y :: T) := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem mx
  have a : (u ++ X :: v).Perm (X :: (u ++ v)) := List.perm_middle
  have b := (List.mem_cons.mp (a.mem_iff.mp my)).resolve_left ne.symm
  obtain ⟨r,s,t⟩ := List.append_of_mem b
  rw [t] at a
  exact ⟨r ++ s,a.trans (List.Perm.cons _ List.perm_middle)⟩

/-- Remove any displayed opposite pair, keeping the actual remaining
models and a witness for the permutation of the original list. -/
theorem remove_pair (letters : Letters L) (mx : X ∈ L) (my : Y ∈ L)
    (e : classOf X = -classOf Y) :
    ∃ T, Letters T ∧ L.Perm (X :: Y :: T) ∧
      classOf (Model.tensorList L) = classOf (Model.tensorList T) := by
  obtain ⟨N⟩ := letters X mx
  have ne : X ≠ Y := by
    rintro rfl
    exact fibonacci_ne_neg (X:=X) N e
  obtain ⟨T,t⟩ := perm_pair mx my ne
  have h : Letters T := fun U m => letters U
    (t.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
  have z : classOf (Model.tensorList L) = classOf (Model.tensorList T) := by
    rw [Model.tensorList_class,Model.tensorList_class,(t.map classOf).sum_eq,
      List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,e,neg_add_cancel_left]
  exact ⟨T,h,t,z⟩

/-- Conversely, a pair of opposite letters can be removed without
changing the Witt class. This contradicts minimality of dimension. -/
theorem anisotropic_iff (letters : Letters L) :
    IsCompletelyAnisotropic ℂ (Model.tensorList L).C ↔ Reduced L := by
  refine ⟨?_,anisotropic letters⟩
  intro a X mx Y my e
  obtain ⟨T,h,t,z⟩ := remove_pair letters mx my e
  have d := (anisotropic_iff_minimal_dimension _).mp a _ z
  rw [dimension letters,dimension h,t.length_eq] at d
  exact (pow_lt_pow_right₀ (show 1 < 2 + φ by linarith [Real.goldenRatio_pos])
    (show T.length < (X :: Y :: T).length by simp)).not_ge d

theorem replicate (N : Fibonacci.Numbering X.C) (n : ℕ) :
    Letters (List.replicate n X) ∧ Reduced (List.replicate n X) := by
  constructor
  · intro Y h
    rw [(List.mem_replicate.mp h).2]
    exact ⟨N⟩
  intro Y y Z z
  rw [(List.mem_replicate.mp y).2,(List.mem_replicate.mp z).2]
  exact fibonacci_ne_neg (X:=X) N

end FibonacciProduct

open FibonacciProduct

theorem fibonacci_power_anisotropic (N : Fibonacci.Numbering X.C) (n : ℕ) :
    IsCompletelyAnisotropic ℂ (X.tensorPower n).C :=
  anisotropic (replicate (X:=X) N n).1 (replicate (X:=X) N n).2

theorem fibonacci_power_minimal (N : Fibonacci.Numbering X.C) (n : ℕ)
    (h : n • classOf X = classOf Y) :
    (2 + φ) ^ n ≤ fusionGlobalFPDim (C:=Y.C) ℂ := by
  have q := (anisotropic_iff_minimal_dimension _).mp (fibonacci_power_anisotropic (X:=X) N n)
    Y ((Model.tensorPower_class X n).trans h)
  rwa [Model.tensorPower_dim,N.globalFPDim_real] at q

/-- Infinite order in the categorical Witt group, for either orientation
of the Fibonacci or Yang–Lee fusion category. -/
theorem fibonacci_order (N : Fibonacci.Numbering X.C) : addOrderOf (classOf X) = 0 := by
  rw [addOrderOf_eq_zero_iff']
  intro n pos e
  have q := fibonacci_power_minimal (X:=X) (Y:=vec ℂ) N n (e.trans vec_zero.symm)
  have d : fusionGlobalFPDim (C:=(vec ℂ).C) ℂ = 1 :=
    FiniteVectorSpaces.fusionGlobalFPDim_eq_one ℂ
  exact (one_lt_pow₀ (show 1 < 2 + φ by linarith [Real.goldenRatio_pos]) pos.ne').not_ge
    (q.trans d.le)

theorem fibonacci_zsmul_injective (N : Fibonacci.Numbering X.C) :
    Function.Injective fun n : ℤ => n • classOf X := by
  intro m n h
  simpa [fibonacci_order (X:=X) N] using (zsmul_eq_zsmul_iff_modEq.mp h)

end CatLib.Witt
