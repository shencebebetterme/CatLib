module

public import CatLib.TQFT.TensorChannels
public import CatLib.TQFT.Blocks
public import CatLib.CategoryTheory.Monoidal.WordCoherence
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.ULift

/-!
# Fusion trees with arbitrary multiplicities

A parenthesized word in `C` is an ordered rooted tree. At an internal
vertex with incoming edge `T` and outgoing edges `i,j` we place the
entire space `Hom(T,Xᵢ ⊗ Xⱼ)`. The leaf `X` carries `Hom(T,X)`,
allowing nonsimple external colors. The tensor product over vertices and
direct sum over internal edge labels are performed recursively. No bases
or multiplicity-free hypotheses are needed.

See Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§§5.4–5.5, for the factorization of a block into pairs of pants.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical DirectSum TensorProduct
namespace CatLib.ModularFunctor.FusionTree
set_option backward.isDefEq.respectTransparency false
universe v u
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C]
local notation "Tree" => FreeMonoidalCategory C
local notation "S" => SimpleClass C

section Space
variable [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The sum over outgoing colors at one fork. Each child retains its own
tree space, and the last factor is the trivalent multiplicity space. -/
abbrev fork (A B : C → ModuleCat.{max u v} k) (T : C) :=
  ⨁ i : S, (A i.rep) ⊗[k] (⨁ j : S, (B j.rep) ⊗[k] (T ⟶ i.rep ⊗ j.rep))

/-- Vertex tensors and internal edge sums for an ordered fusion tree.
The universe lift at a leaf accommodates large indexing types. -/
def space : Tree → C → ModuleCat.{max u v} k
  | .unit, T => ModuleCat.of k (ULift.{u} (T ⟶ 𝟙_ C))
  | .of X, T => ModuleCat.of k (ULift.{u} (T ⟶ X))
  | .tensor A B, T => ModuleCat.of k (fork k (space A) (space B) T)

end Space

variable [IsAlgClosed k] [FusionCategory k C]
local notation "obj" => FreeMonoidalCategory.projectObj (id : C → C)

/-- Contracting a fork needs only the two child equivalences, with
independent labels on their incoming edges. -/
def contract (A B : C → ModuleCat.{max u v} k) (X Y T : C)
    (a : ∀ i : S, (A i.rep) ≃ₗ[k] (i.rep ⟶ X))
    (b : ∀ i : S, (B i.rep) ≃ₗ[k] (i.rep ⟶ Y)) :
    fork k A B T ≃ₗ[k] (T ⟶ X ⊗ Y) :=
  DirectSum.congrLinearEquiv (fun i : S =>
    TensorProduct.congr (a i)
      (DirectSum.congrLinearEquiv (fun j : S =>
        TensorProduct.congr (b j) (LinearEquiv.refl k (T ⟶ i.rep ⊗ j.rep))) ≪≫ₗ
        rightChannels k i.rep Y T)) ≪≫ₗ
    leftChannels k X Y T

/-- Insert one tensor into the direct sum over pairs of edge labels. -/
def vertex (A B : C → ModuleCat.{max u v} k) (T : C) (i j : S)
    (x : A i.rep) (y : B j.rep) (f : T ⟶ i.rep ⊗ j.rep) : fork k A B T :=
  DirectSum.lof k _ (fun s : S => (A s.rep) ⊗[k]
    (⨁ t : S, (B t.rep) ⊗[k] (T ⟶ s.rep ⊗ t.rep))) i
    (x ⊗ₜ[k] DirectSum.lof k _ (fun t : S =>
      (B t.rep) ⊗[k] (T ⟶ i.rep ⊗ t.rep)) j (y ⊗ₜ[k] f))

theorem contract_vertex (A B : C → ModuleCat.{max u v} k) (X Y T : C)
    (a : ∀ i : S, (A i.rep) ≃ₗ[k] (i.rep ⟶ X))
    (b : ∀ i : S, (B i.rep) ≃ₗ[k] (i.rep ⟶ Y))
    (i j : S) (x : A i.rep) (y : B j.rep) (f : T ⟶ i.rep ⊗ j.rep) :
    contract k A B X Y T a b (vertex k A B T i j x y f) =
      f ≫ (a i x ⊗ₘ b j y) := by
  simp only [contract, vertex, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, LinearEquiv.coe_coe, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  change leftChannels k X Y T (leftChannel k X Y T i (a i x)
    (rightChannels k i.rep Y T (rightChannel k _ _ T j (b j y) f))) = _
  rw [leftChannels_leftChannel, rightChannels_rightChannel, Category.assoc, ← tensorHom_def']

/-- Sew every trivalent vertex. The inverse cuts first the left and then
the right edge at each fork. -/
def realize : (A : Tree) → (T : C) → (space k A T) ≃ₗ[k] (T ⟶ obj A)
  | .unit, _ => ULift.moduleEquiv
  | .of _, _ => ULift.moduleEquiv
  | .tensor A B, T => contract k (space k A) (space k B) (obj A) (obj B) T
      (fun i => realize A i.rep) (fun j => realize B j.rep)

/-- Place two subtree states `x,y` above the trivalent vertex `f`, in
the summand with edge labels `i,j`. -/
def join (A B : Tree) (T : C) (i j : S) (x : space k A i.rep)
    (y : space k B j.rep) (f : T ⟶ i.rep ⊗ j.rep) : space k (.tensor A B) T :=
  vertex k (space k A) (space k B) T i j x y f

/-- On a pure vertex the sewing is precisely `f ≫ (⟦x⟧ ⊗ₘ ⟦y⟧)`. -/
theorem realize_join (A B : Tree) (T : C) (i j : S) (x : space k A i.rep)
    (y : space k B j.rep) (f : T ⟶ i.rep ⊗ j.rep) :
    realize k (.tensor A B) T (join k A B T i j x y f) =
      f ≫ (realize k A i.rep x ⊗ₘ realize k B j.rep y) := by
  exact contract_vertex k (space k A) (space k B) (obj A) (obj B) T
    (fun i => realize k A i.rep) (fun j => realize k B j.rep) i j x y f

/-- Changing the tree applies the structural map on its realized tensor. -/
def changeTree (T : C) {A B : Tree} (h : TensorWord.leaves A = TensorWord.leaves B) :
    (space k A T) ≃ₗ[k] (space k B T) :=
  realize k A T ≪≫ₗ Linear.homCongr k (Iso.refl T) (TensorWord.compare id h) ≪≫ₗ
    (realize k B T).symm

theorem realize_changeTree (T : C) {A B : Tree} (h : TensorWord.leaves A = TensorWord.leaves B)
    (x : space k A T) :
    realize k B T (changeTree k T h x) =
      realize k A T x ≫ (TensorWord.compare id h).hom := by
  rw [changeTree, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]

/-- Every sequence of changes between trees with the same ordered leaves
gives the same map, including the two paths around the pentagon. -/
theorem changeTree_trans (T : C) {A B D : Tree}
    (h : TensorWord.leaves A = TensorWord.leaves B)
    (l : TensorWord.leaves B = TensorWord.leaves D) :
    changeTree k T h ≪≫ₗ changeTree k T l = changeTree k T (h.trans l) := by
  ext x
  apply (realize k D T).injective
  rw [LinearEquiv.trans_apply, realize_changeTree, realize_changeTree, realize_changeTree,
    Category.assoc, TensorWord.compare_trans]

@[simp] theorem changeTree_refl (T : C) (A : Tree) :
    changeTree k T (A := A) (B := A) rfl = LinearEquiv.refl k _ := by
  ext x
  apply (realize k A T).injective
  rw [realize_changeTree, TensorWord.compare_refl, Iso.refl_hom, Category.comp_id]
  rfl

end CatLib.ModularFunctor.FusionTree
