/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:27:33 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TensorPresentation

/-! # Tensoring a linear action with a finite Hom space

An action of the endomorphisms of `P` on `V` can be tensored with
`Hom(P,X)` even when the abelian target has only finite colimits.
Take one copy of `V` per basis vector and impose the balancing relation
on basis vectors of the endomorphisms and of the Hom space.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Preadditive
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D] {P : C} {V : D}

/-- An endomorphism algebra action written directly on the underlying Hom spaces. -/
structure LinearEndAction (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D] (P : C) (V : D) where
  map : (P ⟶ P) →ₗ[k] (V ⟶ V)
  map_id : map (𝟙 P) = 𝟙 V
  map_comp (f g : P ⟶ P) : map (f ≫ g) = map f ≫ map g

namespace LinearEndAction

variable (ρ : LinearEndAction k P V)

def action : End P →+* End V where
  toFun a := .of (ρ.map a.asHom)
  map_zero' := End.ext (map_zero ρ.map)
  map_add' _ _ := End.ext (map_add ρ.map _ _)
  map_one' := End.ext ρ.map_id
  map_mul' _ _ := End.ext (ρ.map_comp _ _)

/-- The balanced tensor of `V` with the right module `Hom(P,X)`. -/
structure Tensor (X : C) where
  obj : D
  pair : (P ⟶ X) →ₗ[k] (V ⟶ obj)
  balance (a : P ⟶ P) (x : P ⟶ X) : pair (a ≫ x) = ρ.map a ≫ pair x
  universal {Y : D} (b : (P ⟶ X) →+ (V ⟶ Y))
      (hb : ∀ a : P ⟶ P, ∀ x : P ⟶ X, b (a ≫ x) = ρ.map a ≫ b x) :
    ∃! g : obj ⟶ Y, ∀ x, pair x ≫ g = b x

variable [FiniteDimensional k (P ⟶ P)] (X : C) [FiniteDimensional k (P ⟶ X)]

/-- Finite bases suffice for both generators and relations. -/
def tensor : ρ.Tensor X := by
  let I := Fin (Module.finrank k (P ⟶ X))
  let L := Fin (Module.finrank k (P ⟶ P))
  let b := Module.finBasis k (P ⟶ X)
  let d := Module.finBasis k (P ⟶ P)
  let W (_ : I) := V
  let t : (P ⟶ X) →ₗ[k] (V ⟶ ⨁ W) := b.constr k (biproduct.ι W)
  have ht (i : I) : t (b i) = biproduct.ι W i := b.constr_basis k _ i
  let r (j : L × I) := t (d j.1 ≫ b j.2) - ρ.map (d j.1) ≫ t (b j.2)
  let R := biproduct.desc (f := fun _ : L × I => V) r
  let π := cokernel.π R
  let u := (Linear.rightComp k V π).comp t
  have hu (x : P ⟶ X) : u x = t x ≫ π := rfl
  have bal (a : P ⟶ P) (x : P ⟶ X) : u (a ≫ x) = ρ.map a ≫ u x := by
    have base (j : L) :
        u.comp (Linear.leftComp k X (d j)) = (Linear.leftComp k _ (ρ.map (d j))).comp u := by
      apply b.ext
      intro i
      have rel : r (j,i) ≫ π = 0 := by
        rw [← biproduct.ι_desc r (j,i)]
        exact (Category.assoc _ R π).trans (by simp [π])
      change (t (d j ≫ b i) - ρ.map (d j) ≫ t (b i)) ≫ π = 0 at rel
      rw [sub_comp, sub_eq_zero, Category.assoc] at rel
      exact rel
    have lin : u.comp (Linear.rightComp k P x) = (Linear.rightComp k V (u x)).comp ρ.map := by
      apply d.ext
      intro j
      exact LinearMap.congr_fun (base j) x
    exact LinearMap.congr_fun lin a
  refine ⟨_,u,bal,?_⟩
  intro Y f hf
  let g : (P ⟶ X) →ₗ[k] (V ⟶ Y) :=
    { toFun := f
      map_add' := map_add f
      map_smul' := by
        intro a x
        simpa [Linear.smul_comp,ρ.map_id] using hf (a • 𝟙 P) x }
  let l := biproduct.desc (f := W) (fun i => f (b i))
  have hl : (Linear.rightComp k V l).comp t = g := by
    apply b.ext
    intro i
    change t (b i) ≫ l = f (b i)
    rw [ht]
    exact biproduct.ι_desc _ _
  have val (x : P ⟶ X) : t x ≫ l = f x := LinearMap.congr_fun hl x
  have kill : R ≫ l = 0 := by
    apply biproduct.hom_ext'
    intro j
    rw [← Category.assoc, show biproduct.ι (fun _ : L × I => V) j ≫ R = r j from
      biproduct.ι_desc _ _, comp_zero]
    dsimp only [r]
    rw [sub_comp,Category.assoc,val,val,hf,sub_self]
  refine ⟨cokernel.desc R l kill, fun x => ?_, fun m hm => ?_⟩
  · rw [hu, Category.assoc, show π ≫ cokernel.desc R l kill = l from cokernel.π_desc _ _ _, val]
  · apply (cancel_epi π).mp
    rw [show π ≫ cokernel.desc R l kill = l from cokernel.π_desc _ _ _]
    apply biproduct.hom_ext'
    intro i
    rw [← ht, ← Category.assoc, val]
    exact hm (b i)

end LinearEndAction
end CatLib
