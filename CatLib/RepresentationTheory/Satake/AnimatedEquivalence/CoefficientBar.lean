/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Cobordism.Bisimplicial.Diagonal
public import CatLib.HigherCategory.SigmaWeakEquivalence

@[expose] public section
/-! # The bar construction of a presheaf and a functor to sets -/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {J J' : Type} [Category.{u} J] [Category.{u} J']

/-- The chains of objects with a coefficient at the first one. -/
abbrev CoefficientChain (Φ : J ⥤ Type u) (n : ℕ) : Type u :=
  Σ c : ComposableArrows J n, Φ.obj (c.obj 0)

/-- The chain along an operator. -/
abbrev pullChain {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (c : ComposableArrows J n.unop.len) :
    ComposableArrows J l.unop.len :=
  c.whiskerLeft θ.unop.toOrderHom.monotone.functor

/-- The map from the first object of a chain to the first one along an operator. -/
abbrev firstMap {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (c : ComposableArrows J n.unop.len) :
    c.obj 0 ⟶ (pullChain θ c).obj 0 :=
  c.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))

/-- The map from the last object along an operator to the last object of a chain. -/
abbrev lastMap {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l) (c : ComposableArrows J n.unop.len) :
    (pullChain θ c).obj (Fin.last _) ⟶ c.obj (Fin.last _) :=
  c.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _))))

/-- A chain with a coefficient, along an operator. -/
abbrev pullCoefficient {Φ : J ⥤ Type u} {n l : SimplexCategoryᵒᵖ} (θ : n ⟶ l)
    (i : CoefficientChain Φ n.unop.len) : CoefficientChain Φ l.unop.len :=
  ⟨pullChain θ i.1, Φ.map (firstMap θ i.1) i.2⟩

/-- An identity acts trivially. -/
theorem presheafMap_id_app (P : Jᵒᵖ ⥤ SSet.{u}) {a : J} {m : SimplexCategoryᵒᵖ}
    (x : (P.obj (op a)).obj m) {f : a ⟶ a} (hf : f = 𝟙 a) : (P.map f.op).app m x = x := by
  rw [hf, op_id, P.map_id]
  rfl

/-- A composite acts by the iterated action. -/
theorem presheafMap_comp_app (P : Jᵒᵖ ⥤ SSet.{u}) {a b c : J} (f : a ⟶ b) (g : b ⟶ c) {h : a ⟶ c}
    (e : h = f ≫ g) {m : SimplexCategoryᵒᵖ} (x : (P.obj (op c)).obj m) :
    (P.map h.op).app m x = (P.map f.op).app m ((P.map g.op).app m x) := by
  rw [e, op_comp, P.map_comp]
  rfl

/-- The simplices of the bar construction: a chain with a coefficient at the first object and a
simplex at the last. -/
abbrev BarSimplex (P : Jᵒᵖ ⥤ SSet.{u}) (Φ : J ⥤ Type u) (n : ℕ) (m : SimplexCategoryᵒᵖ) : Type u :=
  Σ i : CoefficientChain Φ n, (P.obj (op (i.1.obj (Fin.last _)))).obj m

/-- Simplices over one chain agree when their entries do. -/
theorem barSimplex_ext {P : Jᵒᵖ ⥤ SSet.{u}} {Φ : J ⥤ Type u} {n : ℕ} {m : SimplexCategoryᵒᵖ}
    {c : ComposableArrows J n} {g g' : Φ.obj (c.obj 0)}
    {x x' : (P.obj (op (c.obj (Fin.last _)))).obj m} (h : g = g') (h' : x = x') :
    (⟨⟨c, g⟩, x⟩ : BarSimplex P Φ n m) = ⟨⟨c, g'⟩, x'⟩ := by
  subst h h'
  rfl

/-- The two-sided bar construction of a presheaf of simplicial sets and a functor to sets, as a
simplicial object: chains with a coefficient at the first object and a simplex at the last. -/
def coefficientBar (P : Jᵒᵖ ⥤ SSet.{u}) (Φ : J ⥤ Type u) : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj n := sigmaSSet fun i : CoefficientChain Φ n.unop.len => P.obj (op (i.1.obj (Fin.last _)))
  map {n l} θ := sigmaDesc fun i => P.map (lastMap θ i.1).op ≫
    sigmaInj (fun i : CoefficientChain Φ l.unop.len => P.obj (op (i.1.obj (Fin.last _))))
      (pullCoefficient θ i)
  map_id n := by
    ext m ⟨⟨c, g⟩, x⟩
    exact barSimplex_ext (P := P) ((congrArg (fun h => Φ.map h g) (c.map_id 0)).trans
      (Functor.map_id_apply Φ _ g)) (presheafMap_id_app P x (c.map_id _))
  map_comp {n l r} θ θ' := by
    ext m ⟨⟨c, g⟩, x⟩
    exact barSimplex_ext (P := P) (c := pullChain (θ ≫ θ') c)
      ((congrArg (fun h => Φ.map h g) (c.map_comp (homOfLE _) (homOfLE _))).trans
        (Functor.map_comp_apply Φ _ _ g))
      (presheafMap_comp_app P (lastMap θ' (pullChain θ c)) (lastMap θ c)
        (c.map_comp (homOfLE _) (homOfLE _)) x)

variable {P : Jᵒᵖ ⥤ SSet.{u}} {P' : J'ᵒᵖ ⥤ SSet.{u}} {Φ : J ⥤ Type u} {Φ' : J' ⥤ Type u}

variable (P Φ) in
/-- An object with a simplex of a presheaf and a coefficient. -/
@[ext]
structure TwistedElement (m : SimplexCategoryᵒᵖ) : Type u where
  /-- The object. -/
  base : J
  /-- The simplex. -/
  simplex : (P.obj (op base)).obj m
  /-- The coefficient. -/
  coefficient : Φ.obj base

namespace TwistedElement

variable {m : SimplexCategoryᵒᵖ}

/-- The maps that carry simplices back and coefficients forward. -/
@[ext]
structure Hom (a b : TwistedElement P Φ m) : Type u where
  /-- The map of objects. -/
  base : a.base ⟶ b.base
  map_simplex : (P.map base.op).app m b.simplex = a.simplex
  map_coefficient : Φ.map base a.coefficient = b.coefficient

instance : Category.{u} (TwistedElement P Φ m) where
  Hom := Hom
  id a := ⟨𝟙 _, presheafMap_id_app P _ rfl, Functor.map_id_apply Φ _ _⟩
  comp f g := ⟨f.base ≫ g.base, by
    rw [presheafMap_comp_app P f.base g.base rfl, g.map_simplex, f.map_simplex], by
    rw [Functor.map_comp_apply, f.map_coefficient, g.map_coefficient]⟩
  id_comp f := Hom.ext (Category.id_comp f.base)
  comp_id f := Hom.ext (Category.comp_id f.base)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base)

theorem hom_ext {a b : TwistedElement P Φ m} {f g : a ⟶ b} (h : f.base = g.base) : f = g :=
  Hom.ext h

variable (P Φ m) in
/-- The object of a twisted element. -/
def forget : TwistedElement P Φ m ⥤ J where
  obj a := a.base
  map f := f.base

/-- The map of objects of an identification. -/
theorem eqToHom_base {a b : TwistedElement P Φ m} (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg base h) := by
  subst h
  rfl

variable (P Φ m) in
/-- A chain of twisted elements, as a simplex of the bar construction. -/
def chains : nerve (TwistedElement P Φ m) ⟶ (coefficientBar P Φ).flip.obj m where
  app n := ↾fun s => (⟨⟨s ⋙ forget P Φ m, (s.obj 0).coefficient⟩,
    (s.obj (Fin.last _)).simplex⟩ : BarSimplex P Φ n.unop.len m)
  naturality n l θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact barSimplex_ext (P := P) (c := pullChain θ (s ⋙ forget P Φ m))
      (s.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))).map_coefficient.symm
      (s.map (homOfLE (Fin.le_last (θ.unop.toOrderHom (Fin.last _))))).map_simplex.symm

/-- The chain of twisted elements of a simplex of the bar construction. -/
def ofBarSimplex {n : ℕ} (s : BarSimplex P Φ n m) : ComposableArrows (TwistedElement P Φ m) n where
  obj i := ⟨s.1.1.obj i, (P.map (s.1.1.map (homOfLE (Fin.le_last i))).op).app m s.2,
    Φ.map (s.1.1.map (homOfLE (Fin.zero_le i))) s.1.2⟩
  map {i j} f := ⟨s.1.1.map f,
    (presheafMap_comp_app P (s.1.1.map f) (s.1.1.map (homOfLE (Fin.le_last j)))
      (s.1.1.map_comp f (homOfLE (Fin.le_last j))) s.2).symm,
    ((congrArg (fun h => Φ.map h s.1.2) (s.1.1.map_comp (homOfLE (Fin.zero_le i)) f)).trans
      (Functor.map_comp_apply Φ _ _ _)).symm⟩
  map_id i := hom_ext (s.1.1.map_id i)
  map_comp f g := hom_ext (s.1.1.map_comp f g)

instance : IsIso (chains P Φ m) := by
  have : ∀ n, IsIso ((chains P Φ m).app n) := fun n => by
    refine (CategoryTheory.isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun s => ofBarSimplex (n := n.unop.len) s, fun s => ?_, fun s => ?_⟩)
    · let t : ComposableArrows (TwistedElement P Φ m) n.unop.len := s
      have h : ∀ i, (ofBarSimplex (n := n.unop.len) ((chains P Φ m).app n s)).obj i = t.obj i :=
        fun i => TwistedElement.ext rfl (heq_of_eq (t.map (homOfLE (Fin.le_last i))).map_simplex)
          (heq_of_eq (t.map (homOfLE (Fin.zero_le i))).map_coefficient)
      refine CategoryTheory.Functor.ext h fun i j f => hom_ext ?_
      change (t.map f).base = (eqToHom (h i)).base ≫ (t.map f).base ≫ (eqToHom (h j).symm).base
      rw [eqToHom_base, eqToHom_base]
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact barSimplex_ext (P := P) (c := s.1.1)
        ((congrArg (fun h => Φ.map h s.1.2) (s.1.1.map_id 0)).trans (Functor.map_id_apply Φ _ _))
        (presheafMap_id_app P s.2 (s.1.1.map_id _))
  exact NatIso.isIso_of_isIso_app _

end TwistedElement

/-- The diagonal of a bisimplicial set does not depend on which direction comes first. -/
def diagFlipIso (W : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : diag.obj W.flip ≅ diag.obj W :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {n m} θ => by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact NatTrans.naturality_apply (W.map θ) θ x

/-- The diagonal of a map which is a weak equivalence in each degree of the second direction is a
weak equivalence. -/
theorem isWeakEquivalence_diag_map_of_flip {W Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (α : W ⟶ Z)
    (h : ∀ r, IsWeakEquivalence (X := W.flip.obj r) (Y := Z.flip.obj r)
      (((flipFunctor _ _ _).map α).app r)) : IsWeakEquivalence (diag.map α) := by
  have e : diag.map α = (diagFlipIso W).inv ≫ diag.map ((flipFunctor _ _ _).map α) ≫
      (diagFlipIso Z).hom :=
    SSet.hom_ext fun _ => rfl
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_diag_map _ h).comp (isWeakEquivalence_of_isIso _))

end SatakeTheory.AnimatedEquivalence

end
