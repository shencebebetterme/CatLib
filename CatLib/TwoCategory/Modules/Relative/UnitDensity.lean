/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:06:00 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Density

/-! # Detecting cells on pure tensors with a regular factor

A regular input can be replaced by the tensor unit by moving its value
into a neighboring input using the balancing isomorphism. Consequently
the smaller family with that input fixed detects all 2-cells.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
universe u

private theorem app_of_iso {X Y : Type*} [Category* X] [Category* Y] {F G : X ⥤ Y}
    {a b : F ⟶ G} {x y : X} (e : x ≅ y) (h : a.app y = b.app y) : a.app x = b.app x := by
  apply (cancel_mono (G.map e.hom)).mp
  rw [← a.naturality, ← b.naturality, h]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {A B C D : Type (u+1)} [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C)
    (P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)

local infixl:71 " ⊠ " => relativeProduct
local notation "U" => regular k
local notation "T" M:max N:max => (relativeTensor M N).tensor.obj
local notation "pt" M:max N:max m:max n:max => exterior M N m n

/-- Move a regular left input to the first non-regular factor. -/
def reduceRegularLeft (x : A) (m : M.carrier) :
    pt ((U) A) M x m ≅ pt ((U) A) M (𝟙_ A) (x ⊙ₗ m) :=
  ((T ((U) A) M).first m).mapIso (λ_ x).symm ≪≫ (T ((U) A) M).balance (𝟙_ A) x m

/-- Move a regular right input to the factor immediately to its left. -/
def reduceRegularRight (m : M.carrier) (x : B) :
    pt M ((U) B) m x ≅ pt M ((U) B) (m ⊙ᵣ x) (𝟙_ B) :=
  ((T M ((U) B)).second m).mapIso (ρ_ x).symm ≪≫ ((T M ((U) B)).balance m x (𝟙_ B)).symm

/-- Move a regular right input through the outer right lineator of a product. -/
def reduceRegularThird (m : M.carrier) (n : N.carrier) (x : C) :
    pt (M ⊠ N) ((U) C) (pt M N m n) x ≅ pt (M ⊠ N) ((U) C) (pt M N m (n ⊙ᵣ x)) (𝟙_ C) :=
  (M ⊠ N).reduceRegularRight (pt M N m n) x ≪≫
    ((T (M ⊠ N) ((U) C)).first (𝟙_ C)).mapIso ((M.relativeTensor N).outer.rightIso m n x)

section
variable {Z : FiniteSemisimpleBimoduleCategory.{u+1,u} k A C}

/-- Detect 2-cells on triples whose first component is the tensor unit. -/
theorem tripleUnitFirst_ext {F G : (U) A ⊠ M ⊠ N ⟶ Z} {a b : F ⟶ G}
    (h : ∀ m n, a.hom.hom.app (pt ((U) A ⊠ M) N (pt ((U) A) M (𝟙_ A) m) n) =
      b.hom.hom.app (pt ((U) A ⊠ M) N (pt ((U) A) M (𝟙_ A) m) n)) : a = b := by
  apply hom_ext_of_dense (((U) A).triple_dense M N)
  rintro ⟨⟨x,m⟩,n⟩
  exact app_of_iso (((T ((U) A ⊠ M) N).first n).mapIso (M.reduceRegularLeft x m)) (h _ n)

/-- Detect 2-cells on triples whose middle component is the tensor unit. -/
theorem tripleUnitSecond_ext {F G : M ⊠ (U) B ⊠ N ⟶ Z} {a b : F ⟶ G}
    (h : ∀ m n, a.hom.hom.app (pt (M ⊠ (U) B) N (pt M ((U) B) m (𝟙_ B)) n) =
      b.hom.hom.app (pt (M ⊠ (U) B) N (pt M ((U) B) m (𝟙_ B)) n)) : a = b := by
  apply hom_ext_of_dense (M.triple_dense ((U) B) N)
  rintro ⟨⟨m,x⟩,n⟩
  exact app_of_iso (((T (M ⊠ (U) B) N).first n).mapIso (M.reduceRegularRight m x)) (h _ n)

/-- Detect 2-cells on triples whose last component is the tensor unit. -/
theorem tripleUnitThird_ext {F G : M ⊠ N ⊠ (U) C ⟶ Z} {a b : F ⟶ G}
    (h : ∀ m n, a.hom.hom.app (pt (M ⊠ N) ((U) C) (pt M N m n) (𝟙_ C)) =
      b.hom.hom.app (pt (M ⊠ N) ((U) C) (pt M N m n) (𝟙_ C))) : a = b := by
  apply hom_ext_of_dense (M.triple_dense N ((U) C))
  rintro ⟨⟨m,n⟩,x⟩
  exact app_of_iso (M.reduceRegularThird N m n x) (h m _)

end

variable {Z : FiniteSemisimpleBimoduleCategory.{u+1,u} k A D}

/-- Detect 2-cells with a regular second factor on unit-marked quadruples. -/
theorem fourUnitSecond_ext {F G : M ⊠ (U) B ⊠ N ⊠ P ⟶ Z} {a b : F ⟶ G}
    (h : ∀ m n p, a.hom.hom.app ((M.fourGenerators ((U) B) N P).obj (((m,𝟙_ B),n),p)) =
      b.hom.hom.app ((M.fourGenerators ((U) B) N P).obj (((m,𝟙_ B),n),p))) : a = b := by
  apply M.four_ext ((U) B) N P
  intro m x n p
  let e := ((T (M ⊠ (U) B) N).first n).mapIso (M.reduceRegularRight m x)
  exact app_of_iso (((T (M ⊠ (U) B ⊠ N) P).first p).mapIso e) (h _ n p)

/-- Detect 2-cells with a regular third factor on unit-marked quadruples. -/
theorem fourUnitThird_ext {F G : M ⊠ N ⊠ (U) C ⊠ P ⟶ Z} {a b : F ⟶ G}
    (h : ∀ m n p, a.hom.hom.app ((M.fourGenerators N ((U) C) P).obj (((m,n),𝟙_ C),p)) =
      b.hom.hom.app ((M.fourGenerators N ((U) C) P).obj (((m,n),𝟙_ C),p))) : a = b := by
  apply M.four_ext N ((U) C) P
  intro m n x p
  let e := M.reduceRegularThird N m n x
  exact app_of_iso (((T (M ⊠ N ⊠ (U) C) P).first p).mapIso e) (h m _ p)

end CatLib.FiniteSemisimpleBimoduleCategory
