/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Adjoints of functors that commute with right actions commute with them, when the acting
category has duals: the case of right actions, through the monoidal opposite.
-/
public import CatLib.TensorCategory.ActionExact
public import CatLib.TensorCategory.ModuleAdjoint.LeftAdjointLeft
public import CatLib.TensorCategory.ModuleAdjoint.RightAdjointLeft

@[expose] public section
/-! # Adjoints of right module functors -/

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]

section Rigid

variable (D)

/-- If every object of `D` has a left dual, every object of the monoidal opposite of `D`
has a right dual: the same object, with the same evaluation and coevaluation. -/
@[instance_reducible]
def rightRigidCategoryMop [LeftRigidCategory D] : RightRigidCategory Dᴹᵒᵖ where
  rightDual X :=
    { rightDual := mop (ᘁ(unmop X))
      exact := exactPairingMop (ᘁ(unmop X)) (unmop X) }

/-- If every object of `D` has a right dual, every object of the monoidal opposite of `D`
has a left dual: the same object, with the same evaluation and coevaluation. -/
@[instance_reducible]
def leftRigidCategoryMop [RightRigidCategory D] : LeftRigidCategory Dᴹᵒᵖ where
  leftDual X :=
    { leftDual := mop ((unmop X)ᘁ)
      exact := exactPairingMop (unmop X) ((unmop X)ᘁ) }

end Rigid

variable {M : Type u₂} [Category.{v₂} M] [MonoidalRightAction D M]
  {N : Type u₃} [Category.{v₃} N] [MonoidalRightAction D N]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

section Dictionary

/-- A functor with an oplax structure for the right actions of `D` has an oplax structure
for the left actions of the monoidal opposite of `D`, with the same structure morphisms. -/
@[instance_reducible]
def oplaxLeftLinearMopOfOplaxRightLinear (F : M ⥤ N) [F.OplaxRightLinear D] :
    F.OplaxLeftLinear Dᴹᵒᵖ where
  δₗ c m := δᵣ F m c.unmop
  δₗ_naturality_left f m := δᵣ_naturality_right F m f.unmop
  δₗ_naturality_right c _ _ f := δᵣ_naturality_left F f c.unmop
  δₗ_associativity c c' m := δᵣ_associativity F m c'.unmop c.unmop
  δₗ_unitality_inv m := δᵣ_unitality_inv F m

/-- A functor with a lax structure for the right actions of `D` has a lax structure for the
left actions of the monoidal opposite of `D`, with the same structure morphisms. -/
@[instance_reducible]
def laxLeftLinearMopOfLaxRightLinear (F : M ⥤ N) [F.LaxRightLinear D] :
    F.LaxLeftLinear Dᴹᵒᵖ where
  μₗ c m := μᵣ F m c.unmop
  μₗ_naturality_left f m := μᵣ_naturality_right F m f.unmop
  μₗ_naturality_right c _ _ f := μᵣ_naturality_left F f c.unmop
  μₗ_associativity c c' m := μᵣ_associativity F m c'.unmop c.unmop
  μₗ_unitality m := μᵣ_unitality F m

/-- A functor that commutes with the right actions of `D` commutes with the left actions of
the monoidal opposite of `D`, with the same lineators. -/
@[instance_reducible]
def leftLinearMopOfRightLinear (F : M ⥤ N) [F.RightLinear D] : F.LeftLinear Dᴹᵒᵖ where
  __ := laxLeftLinearMopOfLaxRightLinear F
  __ := oplaxLeftLinearMopOfOplaxRightLinear F
  μₗ_comp_δₗ c m := μᵣ_comp_δᵣ F m c.unmop
  δₗ_comp_μₗ c m := δᵣ_comp_μᵣ F m c.unmop

/-- A functor that commutes with the left actions of the monoidal opposite of `D` commutes
with the right actions of `D`, with the same lineators. -/
@[instance_reducible]
def rightLinearOfLeftLinearMop (F : M ⥤ N) [F.LeftLinear Dᴹᵒᵖ] : F.RightLinear D where
  μᵣ m c := μₗ F (mop c) m
  δᵣ m c := δₗ F (mop c) m
  μᵣ_naturality_right m _ _ f := μₗ_naturality_left F f.mop m
  μᵣ_naturality_left f c := μₗ_naturality_right F (mop c) f
  μᵣ_associativity m c c' := μₗ_associativity F (mop c') (mop c) m
  μᵣ_unitality m := μₗ_unitality (C := Dᴹᵒᵖ) F m
  δᵣ_naturality_right m _ _ f := δₗ_naturality_left F f.mop m
  δᵣ_naturality_left f c := δₗ_naturality_right F (mop c) f
  δᵣ_associativity m c c' := δₗ_associativity F (mop c') (mop c) m
  δᵣ_unitality_inv m := δₗ_unitality_inv (C := Dᴹᵒᵖ) F m
  μᵣ_comp_δᵣ m c := μₗ_comp_δₗ F (mop c) m
  δᵣ_comp_μᵣ m c := δₗ_comp_μₗ F (mop c) m

end Dictionary

variable {F : M ⥤ N} {G : N ⥤ M} (adj : F ⊣ G)

section RightAdjoint

section Lax

variable [F.OplaxRightLinear D]

/-- The lax structure morphism `G n ⊙ᵣ d ⟶ G (n ⊙ᵣ d)` of a right adjoint `G` of a functor
`F` with lineators for the right actions: the morphism that corresponds under the
adjunction to the lineator `F (G n ⊙ᵣ d) ⟶ F (G n) ⊙ᵣ d` followed by the action of `d` on
the counit. -/
def rightAdjointμᵣ (n : N) (d : D) : G.obj n ⊙ᵣ d ⟶ G.obj (n ⊙ᵣ d) :=
  adj.homEquiv _ _ (δᵣ F (G.obj n) d ≫ adj.counit.app n ⊵ᵣ d)

/-- The counit of the adjunction is compatible with the lineators of `F` and the lax
structure of its right adjoint, for the right actions. -/
theorem map_rightAdjointμᵣ_comp_counit (n : N) (d : D) :
    F.map (rightAdjointμᵣ adj n d) ≫ adj.counit.app (n ⊙ᵣ d) =
      δᵣ F (G.obj n) d ≫ adj.counit.app n ⊵ᵣ d :=
  letI := oplaxLeftLinearMopOfOplaxRightLinear (D := D) F
  map_rightAdjointμₗ_comp_counit (C := Dᴹᵒᵖ) adj (mop d) n

/-- The unit of the adjunction is compatible with the lineators of `F` and the lax
structure of its right adjoint, for the right actions. -/
theorem unit_comp_map_δᵣ (m : M) (d : D) :
    adj.unit.app (m ⊙ᵣ d) ≫ G.map (δᵣ F m d) =
      adj.unit.app m ⊵ᵣ d ≫ rightAdjointμᵣ adj (F.obj m) d :=
  letI := oplaxLeftLinearMopOfOplaxRightLinear (D := D) F
  unit_comp_map_δₗ (C := Dᴹᵒᵖ) adj (mop d) m

end Lax

variable [F.RightLinear D] [LeftRigidCategory D]

/-- Lemma 2.2.13 for right adjoints and right actions: if every object of `D` has a left
dual, then a right adjoint `G` of a functor `F` that commutes with the right actions of `D`
commutes with them as well, by the inverses of the lax structure morphisms
`rightAdjointμᵣ adj n d`. -/
@[instance_reducible]
noncomputable def rightAdjointRightLinear : G.RightLinear D :=
  letI := leftLinearMopOfRightLinear (D := D) F
  letI := rightRigidCategoryMop D
  letI := rightAdjointLeftLinear (C := Dᴹᵒᵖ) adj
  rightLinearOfLeftLinearMop G

end RightAdjoint

section LeftAdjoint

section Oplax

variable [G.LaxRightLinear D]

/-- The oplax structure morphism `F (m ⊙ᵣ d) ⟶ F m ⊙ᵣ d` of a left adjoint `F` of a functor
`G` with a lax structure for the right actions: the morphism that corresponds under the
adjunction to the action of `d` on the unit followed by the structure morphism
`G (F m) ⊙ᵣ d ⟶ G (F m ⊙ᵣ d)`. -/
def leftAdjointδᵣ (m : M) (d : D) : F.obj (m ⊙ᵣ d) ⟶ F.obj m ⊙ᵣ d :=
  (adj.homEquiv _ _).symm (adj.unit.app m ⊵ᵣ d ≫ μᵣ G (F.obj m) d)

/-- The unit of the adjunction is compatible with the structure morphisms of `G` and the
oplax structure of its left adjoint, for the right actions. -/
theorem unit_comp_map_leftAdjointδᵣ (m : M) (d : D) :
    adj.unit.app (m ⊙ᵣ d) ≫ G.map (leftAdjointδᵣ adj m d) =
      adj.unit.app m ⊵ᵣ d ≫ μᵣ G (F.obj m) d :=
  letI := laxLeftLinearMopOfLaxRightLinear (D := D) G
  unit_comp_map_leftAdjointδₗ (C := Dᴹᵒᵖ) adj (mop d) m

/-- The counit of the adjunction is compatible with the structure morphisms of `G` and the
oplax structure of its left adjoint, for the right actions. -/
theorem map_μᵣ_comp_counit (n : N) (d : D) :
    F.map (μᵣ G n d) ≫ adj.counit.app (n ⊙ᵣ d) =
      leftAdjointδᵣ adj (G.obj n) d ≫ adj.counit.app n ⊵ᵣ d :=
  letI := laxLeftLinearMopOfLaxRightLinear (D := D) G
  map_μₗ_comp_counit (C := Dᴹᵒᵖ) adj (mop d) n

end Oplax

variable [G.RightLinear D] [RightRigidCategory D]

/-- Lemma 2.2.13 for left adjoints and right actions: if every object of `D` has a right
dual, then a left adjoint `F` of a functor `G` that commutes with the right actions of `D`
commutes with them as well, by the oplax structure morphisms `leftAdjointδᵣ adj m d` and
their inverses. -/
@[instance_reducible]
noncomputable def leftAdjointRightLinear : F.RightLinear D :=
  letI := leftLinearMopOfRightLinear (D := D) G
  letI := leftRigidCategoryMop D
  letI := leftAdjointLeftLinear (C := Dᴹᵒᵖ) adj
  rightLinearOfLeftLinearMop F

/-- The lineators of the left adjoint, as a functor that commutes with the right actions,
are the morphisms `leftAdjointδᵣ adj m d`. -/
theorem δᵣ_leftAdjointRightLinear (m : M) (d : D) :
    letI := leftAdjointRightLinear (D := D) adj
    δᵣ F m d = leftAdjointδᵣ adj m d :=
  rfl

end LeftAdjoint

end CatLib.TensorCategory
