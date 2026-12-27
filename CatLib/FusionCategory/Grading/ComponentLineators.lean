/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:16:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MarkedMap

/-! # Component lineators of a marked map -/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.MarkedMap
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.LaxLeftLinear TensorReassociation
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P Q : PicardMultiplication k G B}
    {a : P.CoherentReassociation} {b : Q.CoherentReassociation}
    (p : MarkedMap a b)
local notation "J" => total p

variable (g : G)

def l (T : B) (m : (P.piece g).carrier) : T ⊙ₗ (p.F g).obj m ≅ (p.F g).obj (T ⊙ₗ m) :=
  (OrthogonalSum.fullyFaithful (fun i => (Q.piece i).carrier) g).preimageIso
    (p.s T ((P.tag g).obj m))

def r (m : (P.piece g).carrier) (T : B) : (p.F g).obj m ⊙ᵣ T ≅ (p.F g).obj (m ⊙ᵣ T) :=
  (OrthogonalSum.fullyFaithful (fun i => (Q.piece i).carrier) g).preimageIso
    (p.t T ((P.tag g).obj m))

theorem tag_l (T : B) (m : (P.piece g).carrier) :
    (Q.tag g).map (p.l g T m).hom = (p.s T ((P.tag g).obj m)).hom := by
  unfold l tag
  rw [Functor.FullyFaithful.preimageIso_hom,Functor.FullyFaithful.map_preimage]

theorem tag_r (m : (P.piece g).carrier) (T : B) :
    (Q.tag g).map (p.r g m T).hom = (p.t T ((P.tag g).obj m)).hom := by
  unfold r tag
  rw [Functor.FullyFaithful.preimageIso_hom,Functor.FullyFaithful.map_preimage]

theorem tag_F {m n : (P.piece g).carrier} (f : m ⟶ n) :
    (Q.tag g).map ((p.F g).map f) = (J).map ((P.tag g).map f) :=
  (p.j.total_map f).symm

theorem l_map {T S : B} (f : T ⟶ S) (m : (P.piece g).carrier) :
    f ⊵ₗ (p.F g).obj m ≫ (p.l g S m).hom = (p.l g T m).hom ≫ (p.F g).map (f ⊵ₗ m) := by
  apply (Q.tag g).map_injective
  rw [Functor.map_comp,Functor.map_comp,p.tag_l,p.tag_l,p.tag_F]
  exact p.s_map f ((P.tag g).obj m)

theorem l_natural (T : B) {m n : (P.piece g).carrier} (f : m ⟶ n) :
    T ⊴ₗ (p.F g).map f ≫ (p.l g T n).hom = (p.l g T m).hom ≫ (p.F g).map (T ⊴ₗ f) := by
  apply (Q.tag g).map_injective
  rw [Functor.map_comp,Functor.map_comp,p.tag_l,p.tag_l,p.tag_F,
    ← Q.translateLeft_tag,p.tag_F]
  exact p.s_natural T ((P.tag g).map f)

theorem r_natural {m n : (P.piece g).carrier} (f : m ⟶ n) (T : B) :
    (p.F g).map f ⊵ᵣ T ≫ (p.r g n T).hom = (p.r g m T).hom ≫ (p.F g).map (f ⊵ᵣ T) := by
  apply (Q.tag g).map_injective
  rw [Functor.map_comp,Functor.map_comp,p.tag_r,p.tag_r,p.tag_F,
    ← Q.translateRight_tag,p.tag_F]
  exact p.t_natural T ((P.tag g).map f)

theorem l_assoc (T S : B) (m : (P.piece g).carrier) :
    (αₗ T S ((p.F g).obj m)).inv ≫ (p.l g (T ⊗ S) m).hom =
      T ⊴ₗ (p.l g S m).hom ≫ (p.l g T (S ⊙ₗ m)).hom ≫ (p.F g).map (αₗ T S m).inv := by
  apply (Q.tag g).map_injective
  simp only [Functor.map_comp,← Q.translateLeft_tag,p.tag_l,p.tag_F]
  exact (p.s_assoc T S ((P.tag g).obj m)).symm

instance leftLinear : (p.F g).LeftLinear B :=
  ModuleLineator.ofTensor _ (p.l g) (p.l_map g) (p.l_natural g) (p.l_assoc g)

end CatLib.PicardMultiplication.MarkedMap
