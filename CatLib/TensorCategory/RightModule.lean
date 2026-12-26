/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.LocalModule

@[expose] public section
/-! # Right modules over an algebra in a monoidal category -/

universe w v u

open CategoryTheory MonoidalCategory MonObj

namespace CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A right module over a monoid object `A` of a monoidal category `C`: an object `X` with an
action `act : X ⊗ A ⟶ X` for which the unit of `A` acts as the identity and acting by a product
is acting twice.  These are the objects of the category `C_A`.

Convention: stated for an algebra object of any monoidal category; the sources take a multitensor or braided fusion category.

See more: egno-tensor-categories p.159
See more: lan-kong-wen-modular-extensions p.9 -/
structure RightMod (A : C) [MonObj A] where
  /-- The underlying object. -/
  X : C
  /-- The right action of `A`. -/
  act : X ⊗ A ⟶ X
  /-- The unit of `A` acts as the identity. -/
  act_one : X ◁ η[A] ≫ act = (ρ_ X).hom
  /-- Acting by a product is acting twice. -/
  act_mul : X ◁ μ[A] ≫ act = (α_ X A A).inv ≫ act ▷ A ≫ act

namespace RightMod

variable {A : C} [MonObj A]

/-- The identity commutes with the actions. -/
theorem id_intertwine (M : RightMod A) : M.act ≫ 𝟙 M.X = 𝟙 M.X ▷ A ≫ M.act := by
  simp

/-- A composite of morphisms that commute with the actions commutes with them. -/
theorem comp_intertwine {M N K : RightMod A} {f : M.X ⟶ N.X} {g : N.X ⟶ K.X}
    (hf : M.act ≫ f = f ▷ A ≫ N.act) (hg : N.act ≫ g = g ▷ A ≫ K.act) :
    M.act ≫ f ≫ g = (f ≫ g) ▷ A ≫ K.act := by
  rw [← Category.assoc, hf, Category.assoc, hg]
  simp

/-- A morphism of right modules is a morphism of the underlying objects that commutes with the
actions. -/
def Hom (M N : RightMod A) : Type v :=
  { f : M.X ⟶ N.X // M.act ≫ f = f ▷ A ≫ N.act }

instance category : Category (RightMod A) where
  Hom M N := Hom M N
  id M := ⟨𝟙 M.X, id_intertwine M⟩
  comp f g := ⟨f.1 ≫ g.1, comp_intertwine f.2 g.2⟩

/-- The forgetful functor from right modules to the ambient category. -/
def forget (A : C) [MonObj A] : RightMod A ⥤ C where
  obj M := M.X
  map f := f.1

/-- Morphisms of right modules with the same underlying morphism are equal. -/
@[ext]
theorem hom_ext {M N : RightMod A} {f g : M ⟶ N} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- The zero morphism commutes with the actions. -/
theorem zero_intertwine (M N : RightMod A) :
    M.act ≫ (0 : M.X ⟶ N.X) = (0 : M.X ⟶ N.X) ▷ A ≫ N.act :=
  LocalMod.intertwine_zero M.act N.act

/-- A sum of morphisms that commute with the actions commutes with them. -/
theorem add_intertwine {M N : RightMod A} {f g : M.X ⟶ N.X} (hf : M.act ≫ f = f ▷ A ≫ N.act)
    (hg : M.act ≫ g = g ▷ A ≫ N.act) : M.act ≫ (f + g) = (f + g) ▷ A ≫ N.act :=
  LocalMod.intertwine_add hf hg

/-- The negative of a morphism that commutes with the actions commutes with them. -/
theorem neg_intertwine {M N : RightMod A} {f : M.X ⟶ N.X} (hf : M.act ≫ f = f ▷ A ≫ N.act) :
    M.act ≫ (-f) = (-f) ▷ A ≫ N.act :=
  LocalMod.intertwine_neg hf

/-- A scalar multiple of a morphism that commutes with the actions commutes with them. -/
theorem smul_intertwine {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C]
    {M N : RightMod A} (r : k) {f : M.X ⟶ N.X} (hf : M.act ≫ f = f ▷ A ≫ N.act) :
    M.act ≫ (r • f) = (r • f) ▷ A ≫ N.act :=
  LocalMod.intertwine_smul r hf

/-- The morphisms of `C` between the underlying objects of two right modules that commute with
the actions, as an additive subgroup of all morphisms. -/
def homAddSubgroup (M N : RightMod A) : AddSubgroup (M.X ⟶ N.X) where
  carrier := { f | M.act ≫ f = f ▷ A ≫ N.act }
  zero_mem' := zero_intertwine M N
  add_mem' := add_intertwine
  neg_mem' := neg_intertwine

/-- Right modules over an algebra of a preadditive monoidal category whose tensor product is
additive in each variable form a preadditive category: zero, sums and negatives of module maps
are those of the underlying morphisms. -/
instance preadditive : Preadditive (RightMod A) where
  homGroup M N := inferInstanceAs (AddCommGroup (homAddSubgroup M N))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

instance forget_additive : (forget A).Additive where
  map_add := rfl

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Right modules over an algebra of a `k`-linear monoidal category whose tensor product is
`k`-linear in each variable form a `k`-linear category, the category `C_A`: zero, sums and
negatives of module maps (`preadditive`) and their scalar multiples are those of the underlying
morphisms, so the forgetful functor is linear.

Convention: `k` is any semiring and `C` any linear monoidal category; the source takes a fusion category over a field.

See more: dmno-witt-group-non p.8 -/
instance linear : Linear k (RightMod A) where
  homModule M N :=
    letI : SMul k (M ⟶ N) := ⟨fun r f => ⟨r • f.1, smul_intertwine r f.2⟩⟩
    Function.Injective.module k (forget A).mapAddHom (fun _ _ h => Subtype.ext h) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul ..)

end Preadditive

variable [BraidedCategory C]

end RightMod

end CatLib.TensorCategory
