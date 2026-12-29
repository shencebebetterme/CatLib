/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:05:41 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PropertySRelations
public import CatLib.FusionCategory.Witt.FibonacciFactor
public import CatLib.FusionCategory.Witt.FieldRepresentatives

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

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

/-- The intrinsic rank test for the Fibonacci fusion rule, including
both orientations of the Yang–Lee form. -/
def Model.IsFibonacciType (X : Model k) : Prop :=
  Nat.card (SimpleClass X.C) = 2 ∧ ¬ IsPointedTensorCategory (C:=X.C)

theorem Model.isFibonacciType_iff (X : Model ℂ) :
    X.IsFibonacciType ↔ Nonempty (Fibonacci.Numbering X.C) :=
  ⟨fun h => (RankTwo.nonpointed_iff_fibonacci h.1).mp h.2,
    fun ⟨N⟩ => ⟨N.rank,N.nonpointed⟩⟩

namespace Model.IsFibonacciType
variable {X Y : Model k}

theorem complex (h : X.IsFibonacciType) : X.complexRepresentative.IsFibonacciType :=
  ⟨X.complexRepresentative_rank.trans h.1,mt X.complexRepresentative_pointed.mp h.2⟩

theorem globalFPDim (h : X.IsFibonacciType) :
    fusionGlobalFPDim (C:=X.C) k = 2 + φ := by
  obtain ⟨N⟩ := (Model.isFibonacciType_iff _).mp h.complex
  exact X.complexRepresentative_dim.symm.trans N.globalFPDim_real

theorem anisotropic (h : X.IsFibonacciType) : IsCompletelyAnisotropic k X.C :=
  anisotropic_of_lt_four (X:=X) (by rw [h.globalFPDim]; linarith [Real.goldenRatio_lt_two])

theorem propertyS (h : X.IsFibonacciType) : X.PropertyS :=
  ⟨ClosedSimpleClasses.rank_two_cases h.1,h.2,h.anisotropic⟩

theorem eq_iff (h : X.IsFibonacciType) (g : Y.IsFibonacciType) :
    classOf X = classOf Y ↔ TensorCategory.IsBraidedEquivalent k X.C Y.C := by
  rw [TensorCategory.isBraidedEquivalent_iff_nonempty]
  exact h.propertyS.eq_iff g.propertyS

end Model.IsFibonacciType

section Complex
variable {X Y Z : Model ℂ}

theorem fibonacci_eq_iff (N : Fibonacci.Numbering X.C) (M : Fibonacci.Numbering Y.C) :
    classOf X = classOf Y ↔ TensorCategory.IsBraidedEquivalent ℂ X.C Y.C :=
  Model.IsFibonacciType.eq_iff (X:=X) (Y:=Y) ⟨N.rank,N.nonpointed⟩ ⟨M.rank,M.nonpointed⟩

theorem fibonacci_ne_neg (N : Fibonacci.Numbering X.C) : classOf X ≠ -classOf X := by
  intro h
  have t := (fibonacci_eq_iff (X:=X) (Y:=X.reverse) N N).mp
    (h.trans (reverse_class X).symm)
  exact Fibonacci.not_braided_reverse N.rank N.nonpointed t

end Complex

theorem Model.IsFibonacciType.ne_neg {X : Model k} (h : X.IsFibonacciType) :
    classOf X ≠ -classOf X := by
  obtain ⟨N⟩ := (Model.isFibonacciType_iff _).mp h.complex
  intro e
  apply fibonacci_ne_neg (X:=X.complexRepresentative) N
  rw [X.complexRepresentative_class]
  exact (congrArg (fieldComparison k) e).trans (map_neg _ _)

namespace FibonacciProduct

/-- Every letter has the rank-two nonpointed fusion rule. -/
def Letters (L : List (Model k)) : Prop := ∀ X ∈ L, X.IsFibonacciType

/-- No two letters have mutually reverse braided structures. -/
def Reduced (L : List (Model k)) : Prop :=
  ∀ X ∈ L, ∀ Y ∈ L, classOf X ≠ -classOf Y

section Complex
variable {X Y Z : Model ℂ} {L : List (Model ℂ)}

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
  obtain ⟨M⟩ := (Model.isFibonacciType_iff _).mp (letters Y my)
  apply p.anisotropic_of_disjoint ax (letters Y my).anisotropic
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
  obtain ⟨N⟩ := (Model.isFibonacciType_iff _).mp (letters U mu)
  have nt : ¬ Nonempty (T ≅ 𝟙_ U.C) := by
    rintro ⟨t⟩
    exact nv ⟨i.symm ≪≫ E.F.mapIso t ≪≫ (Functor.Monoidal.εIso E.F).symm⟩
  obtain ⟨a⟩ := FusionCenter.equivalent_of_common_simple ℂ (E.F ⋙ F) G
    (E.ff.comp ff) gg (fun A => comm (E.F.obj A)) N.rank M.rank T W nt (f.mapIso i ≪≫ e)
  exact red U mu Y my ((of_equivalence (X:=U) (Y:=Y.reverse) a).trans (reverse_class Y))

/-- The nonunit simples of smallest dimension in any product are supported
on individual factors. This holds even before cancelling inverse pairs. -/
theorem support (letters : Letters L) (T : List (Model ℂ)) (sub : T ⊆ L) :
    Support L (Model.tensorList T) := by
  induction T with
  | nil => exact support_unit (Model.tensorList_dim [])
  | cons Y T ih =>
    have my := sub List.mem_cons_self
    obtain ⟨M⟩ := (Model.isFibonacciType_iff _).mp (letters Y my)
    exact (ih fun _ h => sub (List.mem_cons_of_mem _ h)).product
      (support_single my M) ((Model.tensorList T).tensorProduct Y)

end Complex
variable {X Y : Model k} {L : List (Model k)}

theorem Letters.complex (l : Letters L) : Letters (L.map Model.complexRepresentative) := by
  intro X h
  obtain ⟨Y,m,rfl⟩ := List.mem_map.mp h
  exact (l Y m).complex

theorem Reduced.complex (r : Reduced L) : Reduced (L.map Model.complexRepresentative) := by
  intro X x Y y e
  obtain ⟨A,a,rfl⟩ := List.mem_map.mp x
  obtain ⟨B,b,rfl⟩ := List.mem_map.mp y
  rw [Model.complexRepresentative_class,Model.complexRepresentative_class,← map_neg] at e
  exact r A a B b ((fieldComparison k).injective e)

theorem Letters.propertyS (l : Letters L) : PropertySProduct.Letters L :=
  fun X m => (l X m).propertyS

theorem Letters.oriented (l : Letters L) : PropertySProduct.Oriented L :=
  fun X m => (l X m).ne_neg

theorem Reduced.propertyS (r : Reduced L) : PropertySProduct.Reduced L :=
  List.pairwise_iff_forall_sublist.mpr fun h =>
    r _ (h.subset List.mem_cons_self) _ (h.subset (List.mem_cons_of_mem _ List.mem_cons_self))

theorem Letters.reduced_iff (l : Letters L) : Reduced L ↔ PropertySProduct.Reduced L := by
  refine ⟨Reduced.propertyS,fun h _ x _ y => ?_⟩
  apply List.Pairwise.forall_of_forall_of_flip (l:=L)
    (R:=fun X Y : Model k => classOf X ≠ -classOf Y) l.oriented h _ x y
  exact List.Pairwise.imp (fun {X Y} n e => n (by rw [e,neg_neg])) h

theorem anisotropic (letters : Letters L) (red : Reduced L) :
    IsCompletelyAnisotropic k (Model.tensorList L).C :=
  PropertySProduct.anisotropic letters.propertyS red.propertyS

theorem dimension (letters : Letters L) :
    fusionGlobalFPDim (C:=(Model.tensorList L).C) k = (2 + φ) ^ L.length := by
  rw [Model.tensorList_dim]
  induction L with
  | nil => simp
  | cons X L ih =>
    rw [List.map_cons,List.prod_cons,(letters X List.mem_cons_self).globalFPDim,
      ih (fun _ h => letters _ (List.mem_cons_of_mem _ h)),List.length_cons,pow_succ']

theorem sum_eq_zero_iff (letters : Letters L) (red : Reduced L) :
    (L.map classOf).sum = 0 ↔ L = [] :=
  PropertySProduct.sum_eq_zero_iff letters.propertyS red.propertyS

omit [IsAlgClosed k] [CharZero k] in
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
  have ne : X ≠ Y := by
    rintro rfl
    exact (letters X mx).ne_neg e
  obtain ⟨T,t⟩ := perm_pair mx my ne
  have h : Letters T := fun U m => letters U
    (t.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
  exact ⟨T,h,t,PropertySProduct.cancel t e⟩

/-- Anisotropy is equivalent to absence of mutually reverse letters. -/
theorem anisotropic_iff (letters : Letters L) :
    IsCompletelyAnisotropic k (Model.tensorList L).C ↔ Reduced L :=
  (PropertySProduct.anisotropic_iff letters.propertyS).trans letters.reduced_iff.symm

theorem replicate (N : X.IsFibonacciType) (n : ℕ) :
    Letters (List.replicate n X) ∧ Reduced (List.replicate n X) := by
  constructor
  · intro Y h
    rw [(List.mem_replicate.mp h).2]
    exact N
  intro Y y Z z
  rw [(List.mem_replicate.mp y).2,(List.mem_replicate.mp z).2]
  exact N.ne_neg

end FibonacciProduct

open FibonacciProduct

namespace Model.IsFibonacciType
variable {X Y : Model k}

theorem power_anisotropic (N : X.IsFibonacciType) (n : ℕ) :
    IsCompletelyAnisotropic k (X.tensorPower n).C :=
  (N.propertyS.power_anisotropic_iff n).mpr (.inr N.ne_neg)

theorem power_minimal (N : X.IsFibonacciType) (n : ℕ)
    (h : n • classOf X = classOf Y) :
    (2 + φ) ^ n ≤ fusionGlobalFPDim (C:=Y.C) k := by
  simpa only [N.globalFPDim] using N.propertyS.power_minimal N.ne_neg n h

/-- Infinite order in the categorical Witt group, for either orientation
of the Fibonacci or Yang–Lee fusion category. -/
theorem order (N : X.IsFibonacciType) : addOrderOf (classOf X) = 0 :=
  N.propertyS.order_zero N.ne_neg

theorem zsmul_injective (N : X.IsFibonacciType) :
    Function.Injective fun n : ℤ => n • classOf X := by
  intro m n h
  simpa [N.order] using (zsmul_eq_zsmul_iff_modEq.mp h)

end Model.IsFibonacciType

variable {X Y : Model ℂ}

theorem fibonacci_power_anisotropic (N : Fibonacci.Numbering X.C) (n : ℕ) :
    IsCompletelyAnisotropic ℂ (X.tensorPower n).C :=
  Model.IsFibonacciType.power_anisotropic (X:=X) ⟨N.rank,N.nonpointed⟩ n

theorem fibonacci_power_minimal (N : Fibonacci.Numbering X.C) (n : ℕ)
    (h : n • classOf X = classOf Y) :
    (2 + φ) ^ n ≤ fusionGlobalFPDim (C:=Y.C) ℂ :=
  Model.IsFibonacciType.power_minimal (X:=X) ⟨N.rank,N.nonpointed⟩ n h

theorem fibonacci_order (N : Fibonacci.Numbering X.C) : addOrderOf (classOf X) = 0 :=
  Model.IsFibonacciType.order (X:=X) ⟨N.rank,N.nonpointed⟩

theorem fibonacci_zsmul_injective (N : Fibonacci.Numbering X.C) :
    Function.Injective fun n : ℤ => n • classOf X :=
  Model.IsFibonacciType.zsmul_injective (X:=X) ⟨N.rank,N.nonpointed⟩

end CatLib.Witt
