module

public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # From tensor representatives to ribbon representatives

The pullback of a braiding and a ribbon twist along a linear tensor
equivalence is a choice on its source. There are only finitely many
such choices on a fixed fusion category over an algebraically closed
field. Selecting one original member for each choice keeps all extra
properties of the input family, in particular modularity.

See Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular
categories*, §4, and Etingof, Nikshych and Ostrik, *On fusion categories*.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u v w

namespace RibbonStructure
section Equivalence
variable (k : Type*) [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [Preadditive C] [Preadditive D] [Preadditive E] [Linear k C] [Linear k D] [Linear k E]
    [RigidCategory C] [RigidCategory D] [RigidCategory E]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]

/-- A `k`-linear braided equivalence `F` preserving the ribbon twists,
so `F.map (θᶜ X) = θᴰ (F.obj X)` for every object `X`. -/
def EquivalentOver (r : RibbonStructure C) (s : RibbonStructure D) : Prop :=
  ∃ F : LinearBraidedEquivalence k C D,
    ∀ X, F.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (F.equiv.functor.obj X)

theorem EquivalentOver.refl (r : RibbonStructure C) : EquivalentOver k r r :=
  ⟨LinearBraidedEquivalence.refl,fun _ => rfl⟩

variable {k} {r : RibbonStructure C} {s : RibbonStructure D} {t : RibbonStructure E}

theorem EquivalentOver.symm (h : EquivalentOver k r s) : EquivalentOver k s r := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F.symm,fun X => ?_⟩
  change F.equiv.inverse.map (s.θ.hom.app X) = r.θ.hom.app (F.equiv.inverse.obj X)
  apply F.equiv.functor.map_injective
  rw [hF]
  apply (cancel_mono (F.equiv.counitIso.hom.app X)).mp
  exact (F.equiv.counitIso.hom.naturality (s.θ.hom.app X)).trans
    (s.θ.hom.naturality (F.equiv.counitIso.hom.app X))

theorem EquivalentOver.trans (h : EquivalentOver k r s) (g : EquivalentOver k s t) :
    EquivalentOver k r t := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG⟩ := g
  refine ⟨F.trans G,fun X => ?_⟩
  exact (congrArg G.equiv.functor.map (hF X)).trans (hG _)

end Equivalence

variable (k : Type*) [Field k] {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, FusionCategory k (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i))

/-- Two indices represent the same ribbon category if they are related
by a linear braided equivalence preserving the twist. -/
def familySetoid : Setoid I where
  r i j := EquivalentOver k (r i) (r j)
  iseqv := ⟨fun _ => EquivalentOver.refl k _,fun h => h.symm,fun h g => h.trans g⟩

/-- Refine a finite list of tensor representatives to a finite list
of ribbon representatives, still drawn from the given family. -/
theorem finite_family_of_tensor_representatives [IsAlgClosed k] (T : Finset I)
    (cover : ∀ i, ∃ j ∈ T, ∃ F : C j ≌ C i, F.functor.Linear k ∧ Nonempty F.functor.Monoidal) :
    ∃ S : Finset I, ∀ i, ∃ j ∈ S, EquivalentOver k (r j) (r i) := by
  classical
  let A := Σ j : T, RibbonChoices (C j)
  let : ∀ j : T, Finite (RibbonChoices (C j)) := fun _ => finite_ribbonChoices k _
  have : Finite A := inferInstanceAs (Finite (Σ j : T, RibbonChoices (C j)))
  let R (a : A) (i : I) : Prop := letI := a.2.1; EquivalentOver k a.2.2 (r i)
  have hall (i : I) : ∃ a, R a i := by
    obtain ⟨j,hj,F,lin,⟨mon⟩⟩ := cover i
    obtain ⟨b,⟨br⟩,tw⟩ := exists_ribbonChoices (r i) F.functor
    let := b.1
    let G : LinearBraidedEquivalence k (C j) (C i) :=
      { equiv := F
        braided := br
        linear := lin
        additive := Functor.additive_of_preserves_binary_products F.functor }
    exact ⟨⟨⟨j,hj⟩,b⟩,G,tw⟩
  let pick : {a : A // ∃ i, R a i} → I := fun a => a.property.choose
  have hf := Set.finite_range pick
  refine ⟨hf.toFinset,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hall i
  let x : {a : A // ∃ i, R a i} := ⟨a,i,ha⟩
  refine ⟨pick x,hf.mem_toFinset.mpr ⟨x,rfl⟩,?_⟩
  let := a.2.1
  have h : EquivalentOver k a.2.2 (r (pick x)) := x.property.choose_spec
  exact h.symm.trans ha

/-- A finite list of ribbon representatives gives finiteness of the
quotient of the original index type by ribbon equivalence. -/
theorem finite_quotient_of_representatives (T : Finset I)
    (h : ∀ i, ∃ j ∈ T, EquivalentOver k (r j) (r i)) :
    Finite (Quotient (familySetoid k r)) := by
  apply Finite.of_surjective (fun i : T => Quotient.mk (familySetoid k r) i.val)
  intro q
  obtain ⟨i,rfl⟩ := Quotient.exists_rep q
  obtain ⟨j,hj,e⟩ := h i
  exact ⟨⟨j,hj⟩,Quotient.sound e⟩


/-- Conversely, finitely many ribbon classes give finitely many numbered
fusion tables. For each class the only freedom is permuting the `n` labels. -/
theorem finite_tables_of_finite_quotient {n : ℕ} (e : ∀ i, Fin n ≃ SimpleClass (C i))
    (h : Finite (Quotient (familySetoid k r))) :
    (Set.range fun i => categoryTable k (e i)).Finite := by
  let Q := Quotient (familySetoid k r)
  let T : Q × Equiv.Perm (Fin n) → FusionTable n :=
    fun a => categoryTable k (a.2.trans (e a.1.out))
  apply (Set.finite_range T).subset
  rintro _ ⟨i,rfl⟩
  let q : Q := Quotient.mk (familySetoid k r) i
  have eq : EquivalentOver k (r q.out) (r i) := Quotient.exact (Quotient.out_eq q)
  obtain ⟨F,_⟩ := eq
  let f := SimpleClass.equivOfEquivalence F.equiv
  let p := (e i).trans (f.symm.trans (e q.out).symm)
  have hp : (p.trans (e q.out)).trans (SimpleClass.equivOfEquivalence F.equiv) = e i := by
    ext
    simp [p,f]
  refine ⟨(q,p),?_⟩
  change categoryTable k (p.trans (e q.out)) = categoryTable k (e i)
  rw [← categoryTable_of_equivalence (k := k) F.equiv,hp]

end RibbonStructure
end CatLib
