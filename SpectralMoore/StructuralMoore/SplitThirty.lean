module

public import Semiplane

/-!
# The two sides and their uniform classes at degree thirty
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V I : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype I]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℝ} {P L : Finset V}
variable (h : Setup G 30 s)
include h

structure Half (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) : Prop where
  size : 2*P.card = Fintype.card V
  same : ∀ i ∈ P, ∀ j ∈ P, j ∉ oddSet G i

theorem both_halves (x : V) : Half G (oddSet G x) ∧ Half G (oddSet G x)ᶜ := by
  have hn : 2*30^2 ≤ Fintype.card V ∨ 17 ≤ 30 := Or.inr (by decide)
  have hs := side_size h hn x
  have hc := card_compl_add_card (oddSet G x)
  refine ⟨⟨hs,fun i hi j hj e => ?_⟩,⟨by omega,fun i hi j hj e => ?_⟩⟩
  · exact (flip_three h hn x e).mp hi hj
  · exact mem_compl.mp hi ((flip_three h hn x e).mpr (mem_compl.mp hj))

theorem opposite_side (hp : Half G P) {i : V} (hi : i ∈ P) : (oddSet G i)ᶜ = P := by
  symm
  apply eq_of_subset_of_card_le (fun j hj => mem_compl.mpr (hp.same i hi j hj))
  have := side_size h (Or.inr (by decide)) i
  have := card_compl_add_card (oddSet G i)
  have := hp.size
  omega

theorem same_class_side (hp : Half G P) {i j : V} (hi : i ∈ P) (hj : j ∈ twins G i) :
    j ∈ P := by
  rw [← opposite_side h hp hi]
  exact mem_compl.mpr (twin_out hj)

theorem opposite_adj (hp : Half G P) {i j : V} (hi : i ∈ P) (e : G.Adj i j) :
    j ∈ Pᶜ := by
  rw [← opposite_side h hp hi,compl_compl]
  exact (flip_side h (Or.inr (by decide)) i e.symm).mpr
    (twin_out (self_twin h i))

theorem class_labels (hp : Half G P) (e : I ≃ ↥P) {a b : ℕ} (ha : 0 < a)
    (ht : ∀ x, (twins G x).card = a) (hb : b*a = Fintype.card I) :
    ∃ g : I → Fin b, Function.Surjective g ∧
      (∀ j, (univ.filter (fun i => g i = j)).card = a) ∧
      ∀ i j, (g i = g j ↔ (e j).val ∈ twins G (e i).val) := by
  let F : I → Finset V := fun i => twins G (e i).val
  let C := univ.image F
  let f : I → ↥C := fun i => ⟨F i,mem_image_of_mem _ (mem_univ i)⟩
  have hf : Function.Surjective f := by
    rintro ⟨c,hc⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact ⟨i,rfl⟩
  have he (i j : I) : f i = f j ↔ (e j).val ∈ twins G (e i).val := by
    rw [twin_iff h,← Subtype.val_inj]
    exact eq_comm
  have hu (c : ↥C) : (univ.filter (fun i => f i = c)).card = a := by
    obtain ⟨i,rfl⟩ := hf c
    rw [← ht (e i).val]
    apply card_bij (fun j _ => (e j).val)
    · intro j hj
      exact (he i j).mp (mem_filter.mp hj).2.symm
    · intro j _ k _ eq
      exact e.injective (Subtype.ext eq)
    · intro v hv
      have hve : v ∈ P := same_class_side h hp (e i).property hv
      obtain ⟨j,hj⟩ := e.surjective ⟨v,hve⟩
      have hj' : (e j).val = v := congrArg Subtype.val hj
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,((he i j).mpr (by rwa [hj'])).symm⟩,hj'⟩
  have hc : Fintype.card ↥C = b := by
    apply Nat.eq_of_mul_eq_mul_right ha
    rw [hb]
    have hs := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
      (fun _ _ => mem_univ _)
    simpa only [hu,sum_const,smul_eq_mul,card_univ] using hs.symm
  let φ := Fintype.equivFinOfCardEq hc
  refine ⟨φ ∘ f,φ.surjective.comp hf,?_,?_⟩
  · intro j
    obtain ⟨c,rfl⟩ := φ.surjective j
    simpa only [Function.comp_apply,φ.injective.eq_iff] using hu c
  · intro i j
    rw [Function.comp_apply,Function.comp_apply,φ.injective.eq_iff,he]

end
end SharpMoore
