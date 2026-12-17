/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:56:03 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.PentagonActions
public import CatLib.TwoCategory.Modules.Relative.PentagonBalance

/-! # The pentagonator for the relative tensor product

The two and three associator composites agree on the generators of the
fully left-associated product, up to the specified comparison. Naturality
and the three balancing equations give its unique extension. The left
and right action equations ensure it is a bimodule isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {A B C D E : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C)
    (P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (Q : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)

local infixl:71 " ⊠ " => relativeProduct
local notation "T" M:max N:max => (relativeTensor M N).tensor.obj
local notation "O" M:max N:max => (relativeTensor M N).outer
local notation "a" M:max N:max P:max => (relativeAssociator M N P).hom
local notation "mn" m:max n:max => M.exterior N m n
local notation "np" n:max p:max => N.exterior P n p
local notation "pq" p:max q:max => P.exterior Q p q
local notation "L" m:max n:max p:max q:max => (M.fourGenerators N P Q).obj (((m,n),p),q)
local notation "R" m:max n:max p:max q:max =>
  M.exterior (N ⊠ (P ⊠ Q)) m (N.exterior (P ⊠ Q) n (P.exterior Q p q))

local notation "ω" => M.pentagonPoint N P Q
local notation "f₁" => (M.pentagonShort N P Q).obj.toFunctor
local notation "f₂" => (M.pentagonLong N P Q).obj.toFunctor
variable (m : M.carrier) (n : N.carrier) (p : P.carrier) (q : Q.carrier)

local notation "J" => M.fourGenerators N P Q
local notation "H" => M.pentagonShort N P Q
local notation "G" => M.pentagonLong N P Q
local notation "w" i:max => M.pentagonPoint N P Q (i).1.1.1 (i).1.1.2 (i).1.2 (i).2

/-- A contraction with the identity reindexing on the right is the
generating shift used in the density theorem. -/
theorem _root_.CatLib.BalancedGenerators.shift_eq_contract
    {C D I X Y Z : Type*} [Category* C] [Category* D] [Category* X] [Category* Y] [Category* Z]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C X] [MonoidalRightAction D X]
    [MonoidalLeftAction D Y] (s : BalancedGenerators C D I X) (B : BalancedBifunctor D X Y Z)
    (i : I) (d : D) (n : Y) :
    (s.shift B i d n).hom = B.contract d (s.rightIso i d).inv (𝟙 (d ⊙ₗ n)) := by
  unfold BalancedBifunctor.contract
  rw [show (𝟙 _ ×ₘ 𝟙 _) = 𝟙 (s.obj i,d ⊙ₗ n) from rfl, B.toFunctor.map_id, Category.comp_id]
  rfl

/-- The comparison commutes with all seven kinds of generating arrows. -/
theorem pentagonPoint_generators (i j) (f : (J).obj i ⟶ (J).obj j) (hf : (J).arrow i j f) :
    (f₁).map f ≫ (w j).hom = (w i).hom ≫ (f₂).map f := by
  cases hf with
  | first i j f h q =>
    cases h with
    | first i j f h p =>
      cases h with
      | first m m' f _ n =>
        exact M.pentagonPoint_naturality N P Q f (𝟙 n) (𝟙 p) (𝟙 q)
      | second m g =>
        exact M.pentagonPoint_naturality N P Q (𝟙 m) g (𝟙 p) (𝟙 q)
      | balance m x n =>
        rw [BalancedGenerators.shift_eq_contract]
        exact M.pentagonPoint_balance₁ N P Q x (Iso.refl (m ⊙ᵣ x)) (Iso.refl (x ⊙ₗ n)) p q
    | second i h =>
      obtain ⟨m,n⟩ := i
      have t := M.pentagonPoint_naturality N P Q (𝟙 m) (𝟙 n) h (𝟙 q)
      rw [show (𝟙 m ×ₘ 𝟙 n) = 𝟙 (m,n) from rfl, (T M N).toFunctor.map_id] at t
      exact t
    | balance i x p =>
      obtain ⟨m,n⟩ := i
      have t := M.pentagonPoint_balance₂ N P Q x m (Iso.refl (n ⊙ᵣ x)) (Iso.refl (x ⊙ₗ p)) q
      simp only [rightStep, Iso.trans_inv, Functor.mapIso_inv, Iso.refl_inv,
        CategoryTheory.Functor.map_id] at t
      erw [Category.id_comp] at t
      rw [BalancedGenerators.shift_eq_contract]
      exact t
  | second i l =>
    obtain ⟨⟨m,n⟩,p⟩ := i
    have t := M.pentagonPoint_naturality N P Q (𝟙 m) (𝟙 n) (𝟙 p) l
    rw [show (𝟙 m ×ₘ 𝟙 n) = 𝟙 (m,n) from rfl, (T M N).toFunctor.map_id,
      show (𝟙 _ ×ₘ 𝟙 p) = 𝟙 ((mn m n),p) from rfl, (T (M ⊠ N) P).toFunctor.map_id] at t
    exact t
  | balance i x q =>
    obtain ⟨⟨m,n⟩,p⟩ := i
    have t := M.pentagonPoint_balance₃ N P Q x m n (Iso.refl (p ⊙ᵣ x)) (Iso.refl (x ⊙ₗ q))
    simp only [rightStep, Iso.trans_inv, Functor.mapIso_inv, Iso.refl_inv,
      CategoryTheory.Functor.map_id] at t
    erw [Category.id_comp] at t
    rw [BalancedGenerators.shift_eq_contract]
    exact t

/-- Existence and uniqueness of the pentagon comparison as a bimodule 2-isomorphism. -/
theorem existsUnique_pentagonator :
    ∃! e : (H) ≅ (G), ∀ i, e.hom.hom.hom.app ((J).obj i) = (w i).hom :=
  existsUnique_iso_of_dense (M.four_dense N P Q) (fun i => w i)
    (M.pentagonPoint_generators N P Q)
    (fun x i => M.pentagonPoint_left N P Q i.1.1.1 i.1.1.2 i.1.2 i.2 x)
    (fun i x => M.pentagonPoint_right N P Q i.1.1.1 i.1.1.2 i.1.2 i.2 x)

/-- The invertible 2-cell comparing two and three successive associators. -/
def relativePentagonator : (H) ≅ (G) :=
  (M.existsUnique_pentagonator N P Q).exists.choose

/-- Evaluation of the pentagonator on an exterior quadruple. -/
theorem relativePentagonator_pure :
    (M.relativePentagonator N P Q).hom.hom.hom.app (L m n p q) = ((ω) m n p q).hom :=
  (M.existsUnique_pentagonator N P Q).exists.choose_spec (((m,n),p),q)

end CatLib.FiniteSemisimpleBimoduleCategory
