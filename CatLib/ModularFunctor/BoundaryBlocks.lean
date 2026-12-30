/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:59:27 +08:00
-/
module

public import CatLib.ModularFunctor.ChannelMoves
public import CatLib.ModularFunctor.PuncturedExchange
public import CatLib.TensorCategory.Module.HochschildTensorFunctor
public import CatLib.TensorCategory.UnitHom

/-! # Label functors of marked surfaces

The genus and ordered boundaries specify the standard cutting. The
boundary labels vary in a product category. A nonseparating cut is
a natural isomorphism to a direct sum of functors. An automorphism
of the exposed handle acts naturally for all the remaining labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor

open CategoryTheory MonoidalCategory Limits InternalHochschild.Words
open scoped Classical TensorProduct DirectSum CategoryTheory.Prod
attribute [local instance] tupleCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k : Type u) [Field k] (C : Type v) [Category.{u} C] [FusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "W" => DavydovYetter.Multilinear.Word
local notation "H" => handleObject (C := C) k
local notation "P" => handleSummand (C := C) k
local notation "R" => Equiv.symm (Fintype.equivFin (SimpleClass C))
local notation "J" => Fin (Fintype.card (SimpleClass C))

/-- Insert one copy of the handle for each nonseparating cut. -/
def boundaryTensor (n : ℕ) : ℕ → W C n ⥤ C
  | 0 => tensorFunctor C n
  | g+1 => boundaryTensor n g ⋙ tensorLeft H

/-- The label functor for a connected marked surface. -/
def boundaryBlock (g n : ℕ) : W C n ⥤ ModuleCat.{u} k :=
  boundaryTensor k C n g ⋙ TensorCategory.unitHom k C

/-- The two sets of labels vary independently on a disjoint union. -/
def disjointBlocks (g n h m : ℕ) : W C n × W C m ⥤ ModuleCat.{u} k :=
  (boundaryBlock k C g n).prod (boundaryBlock k C h m) ⋙ tensor (ModuleCat.{u} k)

variable {C} {g n : ℕ}

theorem boundaryBlock_finite (x : W C n) :
    FiniteDimensional k ((boundaryBlock k C g n).obj x) := by
  change FiniteDimensional k (𝟙_ C ⟶ (boundaryTensor k C n g).obj x)
  infer_instance

theorem disjointBlocks_map {h m : ℕ} {x x' : W C n} {y y' : W C m} (f : x ⟶ x') (a : y ⟶ y')
    (u : (boundaryBlock k C g n).obj x) (v : (boundaryBlock k C h m).obj y) :
    (disjointBlocks k C g n h m).map (f ×ₘ a) (u ⊗ₜ[k] v) =
      ((boundaryBlock k C g n).map f u) ⊗ₜ[k] ((boundaryBlock k C h m).map a v) :=
  ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _

/-- Vary only the indicated boundary in a tuple. -/
def varyBoundary {C : Type v} [Category.{u} C] :
    {n : ℕ} → Fin n → W C n → C ⥤ W C n
  | 0, i, _ => Fin.elim0 i
  | n+1, i, x => Fin.cases (CategoryTheory.Prod.sectL C x.2)
      (fun j => varyBoundary j x.2 ⋙ CategoryTheory.Prod.sectR x.1 (W C n)) i

omit [Fintype (SimpleClass C)] in
theorem varyTensor (i : Fin n) (x : W C n) :
    (varyBoundary i x ⋙ tensorFunctor C n).Additive ∧
      (varyBoundary i x ⋙ tensorFunctor C n).Linear k := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      constructor
      · constructor
        intro A B f a
        let T := tensorFunctor C n
        change (f + a) ⊗ₘ T.map (𝟙 x.2) = f ⊗ₘ T.map (𝟙 x.2) + a ⊗ₘ T.map (𝟙 x.2)
        simp
      · constructor
        intro A B f a
        let T := tensorFunctor C n
        change (a • f) ⊗ₘ T.map (𝟙 x.2) = a • (f ⊗ₘ T.map (𝟙 x.2))
        simp
    | succ j =>
      let T := varyBoundary j x.2 ⋙ tensorFunctor C n
      obtain ⟨h₁, h₂⟩ := ih j x.2
      constructor
      · constructor
        intro A B f a
        change 𝟙 x.1 ⊗ₘ T.map (f+a) = 𝟙 x.1 ⊗ₘ T.map f + 𝟙 x.1 ⊗ₘ T.map a
        simp
      · constructor
        intro A B f a
        change 𝟙 x.1 ⊗ₘ T.map (a • f) = a • (𝟙 x.1 ⊗ₘ T.map f)
        simp

/-- The label functor is additive and linear in each boundary independently. -/
theorem boundaryBlock_multilinear (i : Fin n) (x : W C n) :
    (varyBoundary i x ⋙ boundaryBlock k C g n).Additive ∧
      (varyBoundary i x ⋙ boundaryBlock k C g n).Linear k := by
  have h : (varyBoundary i x ⋙ boundaryTensor k C n g).Additive ∧
      (varyBoundary i x ⋙ boundaryTensor k C n g).Linear k := by
    induction g with
    | zero => exact varyTensor k i x
    | succ g ih =>
      obtain ⟨h₁, h₂⟩ := ih
      let T := (varyBoundary i x ⋙ boundaryTensor k C n g) ⋙ tensorLeft H
      exact ⟨inferInstanceAs T.Additive, inferInstanceAs (T.Linear k)⟩
  obtain ⟨h₁, h₂⟩ := h
  let T := (varyBoundary i x ⋙ boundaryTensor k C n g) ⋙ TensorCategory.unitHom k C
  exact ⟨inferInstanceAs T.Additive, inferInstanceAs (T.Linear k)⟩

/-- Read a tuple in the boundary order of the surface. -/
def boundaryList {C : Type*} : {n : ℕ} → W C n → List C
  | 0, _ => []
  | _+1, x => x.1 :: boundaryList x.2

/-- Comparison with the existing algebraic surface blocks, also for
nonsimple boundary colors. -/
theorem boundaryBlock_obj (x : W C n) :
    ((boundaryBlock k C g n).obj x : Type u) = surfaceBlock (H) g (boundaryList x) := by
  have e : (boundaryTensor k C n g).obj x =
      (List.replicate g (H) ++ boundaryList x).foldr (· ⊗ ·) (𝟙_ C) := by
    induction g with
    | zero =>
      induction n with
      | zero => rfl
      | succ n ih =>
        exact congrArg (x.1 ⊗ ·) (ih x.2)
    | succ g ih =>
      rw [List.replicate_succ, List.cons_append, List.foldr_cons]
      exact congrArg (H ⊗ ·) ih
  exact congrArg (fun Y : C => 𝟙_ C ⟶ Y) e

/-- Sum a family of channel functors, acting separately on the labels
on every summand. Both kinds of cuts use this direct sum. -/
def channelSum {I : Type} {D : Type*} [Category* D]
    (F : I → D ⥤ ModuleCat.{u} k) : D ⥤ ModuleCat.{u} k where
  obj x := ModuleCat.of k (⨁ i, ((F i).obj x : Type u))
  map f := ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map f).hom)
  map_id x := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply DFinsupp.ext
    intro j
    simp
  map_comp f a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply DFinsupp.ext
    intro j
    simp [DirectSum.lmap_apply]

variable (C)

/-- The labels left by the cut are still variables. The exposed pair
on either side of the seam ranges over the simple channels. -/
def cutBlock (g n : ℕ) : W C n ⥤ ModuleCat.{u} k :=
  channelSum k fun j : J =>
    boundaryTensor k C n g ⋙ tensorLeft (P j) ⋙ TensorCategory.unitHom k C

/-- Factorization over a nonseparating cut as an isomorphism of
functors of all remaining boundary labels. -/
def boundaryCut (g n : ℕ) : boundaryBlock k C (g+1) n ≅ cutBlock k C g n :=
  NatIso.ofComponents (fun x =>
    (cutHandle k (𝟙_ C) (tensorRight ((boundaryTensor k C n g).obj x))).toModuleIso) (by
      intro x y f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      apply DFinsupp.ext
      intro j
      let X := (boundaryTensor k C n g).obj x
      let Y := (boundaryTensor k C n g).obj y
      let a := (boundaryTensor k C n g).map f
      change 𝟙_ C ⟶ H ⊗ X at z
      change cutHandle k (𝟙_ C) (tensorRight Y) (z ≫ H ◁ a) j =
        DirectSum.lmap (fun i : J => Linear.rightComp k (𝟙_ C) (P i ◁ a))
          (cutHandle k (𝟙_ C) (tensorRight X) z) j
      erw [DirectSum.lmap_apply, cutHandle_project, cutHandle_project]
      change (z ≫ H ◁ a) ≫ biproduct.π (P) j ▷ Y = (z ≫ biproduct.π (P) j ▷ X) ≫ P j ◁ a
      erw [Category.assoc, Category.assoc, whisker_exchange])

/-- After a separating cut the two components vary independently,
with opposite seam orientations. -/
def splitBlocks (g n h m : ℕ) : W C n × W C m ⥤ ModuleCat.{u} k :=
  channelSum k fun j : J =>
    let i := R j
    (boundaryTensor k C n g ⋙ tensorRight (i.repᘁ : C) ⋙ TensorCategory.unitHom k C).prod
      (boundaryTensor k C m h ⋙ tensorLeft i.rep ⋙ TensorCategory.unitHom k C) ⋙
        tensor (ModuleCat.{u} k)

variable [IsAlgClosed k] in
/-- Use the same finite enumeration as the handle to keep the direct
sum in the universe of the morphism spaces. -/
def numberedSew (X Y : C) :
    (⨁ i : J, separatingChannel k X Y (R i)) ≃ₗ[k] (𝟙_ C ⟶ X ⊗ Y) :=
  (DirectSum.lequivCongrLeft k (M := separatingChannel k X Y)
    (Fintype.equivFin (SimpleClass C))).symm ≪≫ₗ sewSeparating k X Y

variable [IsAlgClosed k] in
theorem numberedSew_single (X Y : C) (i : J) (x : separatingChannel k X Y (R i)) :
    numberedSew k C X Y (DirectSum.lof k _ _ i x) =
    sewSeparating k X Y (DirectSum.lof k _ _ (R i) x) := by
  rw [numberedSew, LinearEquiv.trans_apply]
  apply congrArg (sewSeparating k X Y)
  apply (DirectSum.lequivCongrLeft k (M := separatingChannel k X Y)
    (Fintype.equivFin (SimpleClass C))).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (DirectSum.lequivCongrLeft_lof k rfl x x rfl).symm

variable [IsAlgClosed k] in
theorem numberedSew_natural {X Y X' Y' : C} (a : X ⟶ X') (b : Y ⟶ Y') :
    (numberedSew k C X' Y').toLinearMap ∘ₗ
        (DirectSum.lmap fun i : J =>
          TensorProduct.map (Linear.rightComp k (𝟙_ C) (a ▷ ((R i).repᘁ : C)))
            (Linear.rightComp k (𝟙_ C) ((R i).rep ◁ b))) =
      Linear.rightComp k (𝟙_ C) (a ⊗ₘ b) ∘ₗ (numberedSew k C X Y).toLinearMap := by
  apply DirectSum.linearMap_ext k
  intro i
  apply TensorProduct.ext
  ext u v
  change numberedSew k C X' Y'
    (DirectSum.lmap (fun j : J =>
      TensorProduct.map (Linear.rightComp k (𝟙_ C) (a ▷ ((R j).repᘁ : C)))
        (Linear.rightComp k (𝟙_ C) ((R j).rep ◁ b))) (DirectSum.lof k _ _ i (u ⊗ₜ[k] v))) =
    numberedSew k C X Y (DirectSum.lof k _ _ i (u ⊗ₜ[k] v)) ≫ (a ⊗ₘ b)
  simp only [DirectSum.lmap_lof,
    TensorProduct.map_tmul, numberedSew_single]
  exact sewSeparating_natural k (R i) u v a b

variable [IsAlgClosed k] in
/-- Simultaneous naturality of the separating sewing isomorphism for
all morphisms in the two tuples, for any genera on both sides. -/
def boundarySew (g n h m : ℕ) : splitBlocks k C g n h m ≅
    (boundaryTensor k C n g).prod (boundaryTensor k C m h) ⋙
      tensor C ⋙ TensorCategory.unitHom k C :=
  let A := boundaryTensor k C n g
  let B := boundaryTensor k C m h
  NatIso.ofComponents
    (fun x => (numberedSew k C (A.obj x.1) (B.obj x.2)).toModuleIso) (by
      intro x y f
      exact ModuleCat.hom_ext (numberedSew_natural k C (A.map f.1) (B.map f.2)))

variable {C}

/-- A move on one handle, as a natural isomorphism of the block functor. -/
def boundaryMove (g n : ℕ) (s : Aut H) :
    boundaryBlock k C (g+1) n ≅ boundaryBlock k C (g+1) n :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (boundaryTensor k C n g)
    ((tensoringLeft C).mapIso s.asIso)) (TensorCategory.unitHom k C)

theorem boundaryMove_apply (s : Aut H) (x : W C n) (v : (boundaryBlock k C (g+1) n).obj x) :
    ((boundaryMove k g n s).hom.app x) v =
      v ≫ s.asIso.hom ▷ (boundaryTensor k C n g).obj x := rfl

/-- Open the entire complementary surface as the input to a handle. -/
def boundaryOpen (g : ℕ) (x : W C n) : (boundaryBlock k C (g+1) n).obj x ≃ₗ[k]
    (𝟙_ C ⊗ (ᘁ((boundaryTensor k C n g).obj x) : C) ⟶ H) :=
  let X := (boundaryTensor k C n g).obj x
  (tensorRightHomLinearEquiv k (𝟙_ C) (ᘁX : C) X H).symm

theorem boundaryOpen_move (s : Aut H) (x : W C n)
    (v : (boundaryBlock k C (g+1) n).obj x) :
    boundaryOpen k g x (((boundaryMove k g n s).hom.app x) v) =
      boundaryOpen k g x v ≫ s.asIso.hom := by
  let X := (boundaryTensor k C n g).obj x
  let e := tensorRightHomEquiv (𝟙_ C) (ᘁX : C) X H
  change e.symm (v ≫ s.asIso.hom ▷ X) = e.symm v ≫ s.asIso.hom
  apply e.injective
  unfold e
  rw [Equiv.apply_symm_apply, tensorRightHomEquiv_naturality, Equiv.apply_symm_apply]

section Exchange
variable {D : Type (u+1)} [Category.{u} D] [BraidedFusionCategory k D]
  [Fintype (SimpleClass D)] [IsAlgClosed k] (r : RibbonStructure D)

/-- The linked S-move on the first handle is compatible with all other
handles and all boundary colors. No action on the other labels is chosen. -/
theorem boundaryOpen_exchange (hm : r.IsModular k) (δ : kˣ) (x : W D n)
    (v : (boundaryBlock k D (g+1) n).obj x) :
    boundaryOpen k g x (((boundaryMove k g n (exchangeHandle k r hm δ)).hom.app x) v) =
      puncturedExchange k r hm δ _ (boundaryOpen k g x v) := by
  rw [boundaryOpen_move, onBlock_exchangeHandle]

end Exchange
end CatLib.ModularFunctor
