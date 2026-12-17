/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:47:53 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Square
public import CatLib.TwoCategory.Modules.Relative.Outer
public import CatLib.TensorCategory.Module.GeneratorLineators

/-! # Detecting and extending bimodule 2-cells on exterior tensors

An isomorphism on a dense family extends to a unique bimodule 2-isomorphism
when it respects the generating arrows and both outer actions. In particular,
the components on pure quadruples and quintuples detect coherence equations.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u v

section
variable {k : Type*} [Field k] {C D I : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D]
    {M N : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {J : BalancedGenerators C D I M.carrier} (d : J.IsDense k) {F G : M ⟶ N}
include d

/-- Two bimodule 2-cells agree once their components agree on dense generators. -/
theorem hom_ext_of_dense {a b : F ⟶ G}
    (h : ∀ i, a.hom.hom.app (J.obj i) = b.hom.hom.app (J.obj i)) : a = b :=
  hom_ext (d.ext F.property G.property h)

/-- Descend an equivariant isomorphism given on the generating objects.
Each balancing is one of the arrows in the naturality test. -/
theorem existsUnique_iso_of_dense
    (a : ∀ i, F.obj.toFunctor.obj (J.obj i) ≅ G.obj.toFunctor.obj (J.obj i))
    (nat : ∀ i j f, J.arrow i j f →
      F.obj.toFunctor.map f ≫ (a j).hom = (a i).hom ≫ G.obj.toFunctor.map f)
    (left : ∀ X i, μₗ F.obj.toFunctor X (J.obj i) ≫
       F.obj.toFunctor.map (J.leftIso X i).hom ≫ (a (J.left X i)).hom =
       X ⊴ₗ (a i).hom ≫ μₗ G.obj.toFunctor X (J.obj i) ≫ G.obj.toFunctor.map (J.leftIso X i).hom)
    (right : ∀ i Y, μₗ F.obj.toFunctor (mop Y) (J.obj i) ≫
       F.obj.toFunctor.map (J.rightIso i Y).hom ≫ (a (J.right i Y)).hom =
       (a i).hom ⊵ᵣ Y ≫ μₗ G.obj.toFunctor (mop Y) (J.obj i) ≫ G.obj.toFunctor.map (J.rightIso i Y).hom) :
    ∃! e : F ≅ G, ∀ i, e.hom.hom.hom.app (J.obj i) = (a i).hom := by
  obtain ⟨t,ht⟩ := d.liftIso F.property G.property a nat
  have l : IsModuleNatTrans C t.hom := by
    refine moduleNatTrans_of_generators J.obj d.ext M.leftBy N.leftBy F.property G.property t.hom ?_
    intro X i
    apply (cancel_mono (G.obj.toFunctor.map (J.leftIso X i).hom)).mp
    rw [Category.assoc, ← t.hom.naturality, ht, ht, Category.assoc]
    exact left X i
  have r : IsModuleNatTrans Dᴹᵒᵖ t.hom := by
    refine moduleNatTrans_of_generators J.obj d.ext (fun Y : Dᴹᵒᵖ => M.rightBy Y.unmop)
      (fun Y : Dᴹᵒᵖ => N.rightBy Y.unmop) F.property G.property t.hom ?_
    rintro ⟨Y⟩ i
    apply (cancel_mono (G.obj.toFunctor.map (J.rightIso i Y).hom)).mp
    erw [Category.assoc, ← t.hom.naturality, ht, ht, Category.assoc]
    exact right i Y
  let e : F ≅ G := ObjectProperty.isoMk _ (BimoduleFunctor.isoMk t l r)
  refine ⟨e,ht,fun w hw => Iso.ext (hom_ext_of_dense d ?_)⟩
  intro i
  exact (hw i).trans (ht i).symm

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {A B C D E H : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D] [Category.{u} E] [Category.{u} H]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C]
    [FusionCategory k D] [FusionCategory k E] [FusionCategory k H]
    (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C)
    (P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (Q : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)
    (R : FiniteSemisimpleBimoduleCategory.{u+1,u} k E H)

/-- A pure tensor, with its value in the chosen relative product. -/
abbrev exterior (m : M.carrier) (n : N.carrier) : (M.relativeProduct N).carrier :=
  (M.relativeTensor N).tensor.obj.toFunctor.obj (m,n)

/-- The pure pairs form a dense family, including the middle balancing. -/
theorem pair_dense :
    ((BalancedGenerators.single A B M.carrier).mul (M.relativeTensor N).outer).IsDense k :=
  (BalancedGenerators.single_isDense k).mul (M.relativeTensor N) M.rightBy

/-- The pure triples form a dense family, including the two middle balancings. -/
theorem triple_dense :
    (((BalancedGenerators.single A B M.carrier).mul (M.relativeTensor N).outer).mul
      ((M.relativeProduct N).relativeTensor P).outer).IsDense k :=
  (M.pair_dense N).mul ((M.relativeProduct N).relativeTensor P) (M.relativeProduct N).rightBy

/-- Pure quadruples with all three balancing moves. -/
def fourGenerators :=
  (((BalancedGenerators.single A B M.carrier).mul (M.relativeTensor N).outer).mul
    ((M.relativeProduct N).relativeTensor P).outer).mul
      (((M.relativeProduct N).relativeProduct P).relativeTensor Q).outer

/-- Three successive universal properties give density for quadruples. -/
theorem four_dense : (M.fourGenerators N P Q).IsDense k :=
  (M.triple_dense N P).mul (((M.relativeProduct N).relativeProduct P).relativeTensor Q)
    ((M.relativeProduct N).relativeProduct P).rightBy

/-- Pure quintuples with all four balancing moves. -/
def fiveGenerators :=
  (M.fourGenerators N P Q).mul
    ((((M.relativeProduct N).relativeProduct P).relativeProduct Q).relativeTensor R).outer

/-- Four successive universal properties give density for quintuples. -/
theorem five_dense : (M.fiveGenerators N P Q R).IsDense k :=
  (M.four_dense N P Q).mul ((((M.relativeProduct N).relativeProduct P).relativeProduct Q).relativeTensor R)
    (((M.relativeProduct N).relativeProduct P).relativeProduct Q).rightBy

/-- Equality of bimodule 2-cells out of the fourfold product can be tested on pure quadruples. -/
theorem four_ext {Z : FiniteSemisimpleBimoduleCategory.{u+1,u} k A E}
    {F G : ((M.relativeProduct N).relativeProduct P).relativeProduct Q ⟶ Z} {a b : F ⟶ G}
    (h : ∀ m n p q, a.hom.hom.app ((M.fourGenerators N P Q).obj (((m,n),p),q)) =
      b.hom.hom.app ((M.fourGenerators N P Q).obj (((m,n),p),q))) :
    a = b :=
  hom_ext_of_dense (M.four_dense N P Q) (fun i => h i.1.1.1 i.1.1.2 i.1.2 i.2)

/-- The fivefold case detects equations between composites of pentagonators. -/
theorem five_ext {Z : FiniteSemisimpleBimoduleCategory.{u+1,u} k A H}
    {F G : (((M.relativeProduct N).relativeProduct P).relativeProduct Q).relativeProduct R ⟶ Z}
    {a b : F ⟶ G}
    (h : ∀ m n p q r, a.hom.hom.app ((M.fiveGenerators N P Q R).obj ((((m,n),p),q),r)) =
      b.hom.hom.app ((M.fiveGenerators N P Q R).obj ((((m,n),p),q),r))) :
    a = b :=
  hom_ext_of_dense (M.five_dense N P Q R) (fun i => h i.1.1.1.1 i.1.1.1.2 i.1.1.2 i.1.2 i.2)

end CatLib.FiniteSemisimpleBimoduleCategory
