/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:55:58 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BalancedSchur
public import CatLib.TensorCategory.Module.BalancedTriple

/-!
# Uniqueness up to scalar of balanced reassociations

Given two comparisons `a,b : (m ⊠ n) ⊠ p ≅ m ⊠ (n ⊠ p)`, descend
`b ≫ a⁻¹` along the two relative products. Their compatibility with the
outer left action makes this a module endomorphism of the identity.
On an invertible target it is scalar.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §8.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.IsReassociation
open CategoryTheory MonoidalCategory BalancedGenerators
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u

private theorem square {X : Type*} [Category* X] {i j l m : X}
    {f : i ⟶ j} {g : l ⟶ m} {a b : i ≅ l} {c d : j ≅ m}
    (h : f ≫ c.hom = a.hom ≫ g) (h' : f ≫ d.hom = b.hom ≫ g) :
    f ≫ d.hom ≫ c.inv = (b.hom ≫ a.inv) ≫ f := by
  apply (cancel_mono c.hom).mp
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    h', h, Category.assoc, Iso.inv_hom_id_assoc]

variable {k : Type u} [Field k] {C D E K : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [Category.{u} E] [Category.{u} K]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E] [FusionCategory k K]
    {M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u+1,u} k E K}
    {L : FiniteSemisimpleBimoduleCategory.{u+1,u} k C E}
    {R : FiniteSemisimpleBimoduleCategory.{u+1,u} k D K}
    {X : FiniteSemisimpleBimoduleCategory.{u+1,u} k C K}
    {U : BimoduleTensorProduct.{u,u+1} k C D E M.carrier N.carrier L.carrier}
    {V : BimoduleTensorProduct.{u,u+1} k C E K L.carrier P.carrier X.carrier}
    {W : BimoduleTensorProduct.{u,u+1} k D E K N.carrier P.carrier R.carrier}
    {S : BimoduleTensorProduct.{u,u+1} k C D K M.carrier R.carrier X.carrier}
    {a b : U.tensor.obj.tripleLeft V.tensor.obj ≅ W.tensor.obj.tripleRight S.tensor.obj}
    (ha : IsReassociation U.outer V.outer W.outer S.outer a)
    (hb : IsReassociation U.outer V.outer W.outer S.outer b)

local notation "pair" => BalancedGenerators.mul (single C D M.carrier) U.outer
local notation "word" => BalancedGenerators.mul (pair) V.outer
local notation "uPair" => U.tensor.obj
local notation "vPair" => V.tensor.obj

include ha hb

/-- The two balance squares suffice for naturality on all generating arrows. -/
private theorem ratio_natural (i j) (f : (word).obj i ⟶ (word).obj j) (hf : (word).arrow i j f) :
    f ≫ (b.hom ≫ a.inv).app (j.1.1,j.1.2,j.2) =
      (b.hom ≫ a.inv).app (i.1.1,i.1.2,i.2) ≫ f := by
  cases hf with
  | first i j f hf p =>
    cases hf with
    | first m n f _ l => exact (b.hom ≫ a.inv).naturality (f ×ₘ 𝟙 l ×ₘ 𝟙 p)
    | second m f => exact (b.hom ≫ a.inv).naturality (𝟙 m ×ₘ f ×ₘ 𝟙 p)
    | balance m d n =>
      have eq : ((single C D M.carrier).shift (uPair) m d n).hom =
          ((uPair).balance m d n).hom := by
        change ((uPair).first n).map (𝟙 _) ≫ _ = _
        erw [((uPair).first n).map_id, Category.id_comp]
        rfl
      erw [eq]
      exact square (a := a.app (m ⊙ᵣ d,n,p)) (b := b.app (m ⊙ᵣ d,n,p))
        (c := a.app (m,d ⊙ₗ n,p)) (d := b.app (m,d ⊙ₗ n,p))
        (ha.balance₁ d m n p) (hb.balance₁ d m n p)
  | second i f =>
    obtain ⟨m,n⟩ := i
    have h := (b.hom ≫ a.inv).naturality (𝟙 m ×ₘ 𝟙 n ×ₘ f)
    change (vPair).toFunctor.map ((uPair).toFunctor.map (𝟙 (m,n)) ×ₘ f) ≫ _ = _ ≫
      (vPair).toFunctor.map ((uPair).toFunctor.map (𝟙 (m,n)) ×ₘ f) at h
    erw [(uPair).toFunctor.map_id] at h
    exact h
  | balance i d p =>
    obtain ⟨m,n⟩ := i
    have e := ha.balance₂ d m n p
    have t := hb.balance₂ d m n p
    rw [← Category.assoc] at e t
    exact square (a := a.app (m,n ⊙ᵣ d,p)) (b := b.app (m,n ⊙ᵣ d,p))
      (c := a.app (m,n,d ⊙ₗ p)) (d := b.app (m,n,d ⊙ₗ p)) e t

/-- The left-action square makes the ratio linear on the generators. -/
private theorem ratio_left (t : C) (i) :
    ((word).leftIso t i).hom ≫ (b.hom ≫ a.inv).app (t ⊙ₗ i.1.1,i.1.2,i.2) =
      t ⊴ₗ (b.hom ≫ a.inv).app (i.1.1,i.1.2,i.2) ≫ ((word).leftIso t i).hom := by
  obtain ⟨⟨m,n⟩,p⟩ := i
  let F := MonoidalLeftAction.actionLeft X.carrier t
  have left : ((word).leftIso t ((m,n),p)).hom =
      (V.outer.leftIso t ((uPair).toFunctor.obj (m,n)) p).hom ≫
        ((vPair).first p).map (U.outer.leftIso t m n).hom := by
    change _ ≫ ((vPair).first p).map
      ((U.outer.leftIso t m n).hom ≫ ((uPair).first n).map (𝟙 _)) = _
    erw [((uPair).first n).map_id, Category.comp_id]
    rfl
  have l := ha.left t m n p
  have r := hb.left t m n p
  rw [← Category.assoc, ← left] at l r
  change _ ≫ b.hom.app (t ⊙ₗ m,n,p) ≫ a.inv.app (t ⊙ₗ m,n,p) = F.map (b.hom.app (m,n,p) ≫ a.inv.app (m,n,p)) ≫ _
  rw [F.map_comp]
  exact square (a := F.mapIso (a.app (m,n,p))) (b := F.mapIso (b.app (m,n,p)))
    (c := a.app (t ⊙ₗ m,n,p)) (d := b.app (t ⊙ₗ m,n,p)) l r

/-- Any two balanced reassociations with an invertible target differ by
a single invertible scalar on all triples, over any coefficient field. -/
theorem exists_smul (hX : X.HasInverse) :
    ∃ s : kˣ, ∀ m n p, b.hom.app (m,n,p) = s • a.hom.app (m,n,p) := by
  have dense : (word).IsDense k :=
    ((single_isDense k).mul U M.rightBy).mul V L.rightBy
  obtain ⟨s,hs⟩ := dense.end_scalar hX
    (fun i => (b.hom ≫ a.inv).app (i.1.1,i.1.2,i.2))
    (ha.ratio_natural hb) (ha.ratio_left hb)
  have eq (m : M.carrier) (n : N.carrier) (p : P.carrier) :
      b.hom.app (m,n,p) = s • a.hom.app (m,n,p) := by
    have e : b.hom.app (m,n,p) ≫ a.inv.app (m,n,p) = s • 𝟙 _ := hs ((m,n),p)
    have w := congrArg (· ≫ a.hom.app (m,n,p)) e
    rw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Linear.smul_comp, Category.id_comp] at w
    exact w
  by_cases h : s = 0
  · refine ⟨1,fun m n p => ?_⟩
    have z := eq m n p
    rw [h, zero_smul] at z
    have t := b.hom_inv_id_app (m,n,p)
    rw [z, Limits.zero_comp] at t
    rw [one_smul, z]
    exact (show 𝟙 _ ≫ a.hom.app (m,n,p) = 0 by rw [← t, Limits.zero_comp]).symm.trans
      (Category.id_comp _)
  exact ⟨Units.mk0 s h,eq⟩

end CatLib.BalancedBifunctor.IsReassociation
