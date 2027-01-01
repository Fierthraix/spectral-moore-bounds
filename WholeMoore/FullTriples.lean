module

public import FullSeries

/-!
# Natural density of all Pythagorean alternatives

The upper bound uses a correction for overlap with the two disjoint
progressions from the primitive triples 3,4,5 and 5,12,13. The interpretation
is arithmetic. No existence of a graph is asserted for any degree.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox.Full
open Finset Filter
open scoped Topology Classical

def pattern (k : ℕ) : Prop := ∃ a : ℕ, Pythagorean k a

abbrev Index := Σ _ : ℕ, ℕ
def idx (B : ℕ) : Finset Index := (Icc 1 B).sigma choices
def entry (i : Index) : Pair := moduli i.1 i.2
def initial (B : ℕ) := covers (idx B) entry

theorem mem_idx {B : ℕ} {i : Index} :
    i ∈ idx B ↔ i.1 ≤ B ∧ ok i.1 i.2 := by
  rw [idx,mem_sigma,choices,mem_filter,mem_Icc,mem_Icc]
  constructor
  · exact fun h => ⟨h.1.2,h.2.2⟩
  · rintro ⟨hb,h⟩
    exact ⟨⟨Nat.zero_lt_of_lt h.2.1,hb⟩,⟨h.1,h.2.1.le⟩,h⟩

theorem valid_idx {B : ℕ} {i : Index} (hi : i ∈ idx B) : valid (entry i) :=
  (mem_idx.mp hi).2.valid

theorem pattern_to_pair {k : ℕ} (hp : pattern k) : ∃ d e, ok d e ∧ hit (moduli d e) k := by
  obtain ⟨a,s,t,n,x,hs,ht,_,hx,hc,_,ho,hno,he,hx4,hk,_,hm⟩ := hp
  obtain ⟨d,e,hp,hlt,hcop,hoe,hs',ht',hn'⟩ :=
    euclid_legs hs (by omega) hc ho he
  refine ⟨d,e,⟨hp,hlt,hcop,hoe⟩,?_⟩
  unfold hit moduli
  simp only [← hn',← ht']
  have hno' : n^2 % 4 = 1 := by
    have hn2 := Nat.odd_iff.mp hno
    rw [Nat.pow_mod]
    rcases (show n%4=1 ∨ n%4=3 by omega) with h₁|h₁ <;> rw [h₁]
  refine ⟨?_, Nat.modEq_zero_iff_dvd.mpr (hk ▸ dvd_mul_left _ _),?_⟩
  · change k%4=3
    rw [hk,Nat.mul_mod,hx4,hno']
  · rw [hk,← he,mul_comm,add_mul]
    apply Nat.ModEq.trans _ hm
    exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (t^2) x)).add_left (s^2*x))
      |>.trans (by rw [add_zero])

private theorem triple_of_hit {s t n k : ℕ} (hs : 0 < s) (ht : 1 < t)
    (hc : s.Coprime t) (hs4 : 4 ∣ s) (ho : Odd t) (hn : Odd n) (he : s^2+t^2=n^2)
    (hh : hit (n^2,t^2) k) : pattern k := by
  obtain ⟨hk,hk₀,hk₁⟩ := hh
  change k%4=3 at hk
  change k ≡ 1 [MOD t^2] at hk₁
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp hk₀
  change k = n^2*x at hx
  have hn4 : n^2%4=1 := by
    have h := Nat.odd_iff.mp hn
    rw [Nat.pow_mod]
    rcases (show n%4=1 ∨ n%4=3 by omega) with h₁|h₁ <;> rw [h₁]
  have htn : t < n := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    have : 0 < s^2 := by positivity
    omega
  rw [hx,Nat.mul_mod,hn4,one_mul,Nat.mod_mod] at hk
  refine ⟨x*t^2,s,t,n,x,hs,ht,htn,by omega,hc,hs4,ho,hn,he,hk,hx.trans (mul_comm _ _),rfl,?_⟩
  rw [hx,← he,add_mul] at hk₁
  have hh' := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (t^2) x)).add_left (s^2*x)
  rw [add_zero] at hh'
  exact hh'.symm.trans hk₁

theorem initial_sub {B k : ℕ} (h : initial B k) : pattern k := by
  obtain ⟨⟨d,e⟩,hi,hh⟩ := h
  have hp : ok d e := (mem_idx.mp hi).2
  obtain ⟨hc,ht,hn,he⟩ := hp.primitive
  obtain ⟨hne,hlt,_,ho⟩ := hp
  have hd : 0 < d := by omega
  have hd' : 1 < d^2-e^2 := by
    have := Nat.pow_le_pow_left (show e+1 ≤ d by omega) 2
    have h₁ : e^2+2 ≤ d^2 := by nlinarith
    omega
  have hs4 : 4 ∣ 2*d*e := by
    have := Nat.odd_iff.mp ho
    have h₂ : 2 ∣ d*e := by
      rcases (by omega : 2 ∣ d ∨ 2 ∣ e) with h|h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    rw [mul_assoc]
    exact mul_dvd_mul_left 2 h₂
  exact triple_of_hit (by positivity) hd' hc hs4 ht hn he hh

theorem anchor_density : Density anchors (anchorMass:ℝ) := by
  have h : Density (fun k => hit primary k ∧ hit secondary k) 0 :=
    Density.false_ fun _ h => anchor_disjoint h.1 h.2
  have h₀ := (density_hit primary_valid).union (density_hit secondary_valid) h
  rw [sub_zero] at h₀
  unfold anchorMass
  rw [Rat.cast_add]
  exact h₀

theorem overlap_density {w : Pair} (hw : valid w) :
    Density (fun k => anchors k ∧ hit w k)
      ((mass (merge primary w):ℝ) + (mass (merge secondary w):ℝ)) := by
  have h : Density (fun k => hit (merge primary w) k ∧ hit (merge secondary w) k) 0 := by
    apply Density.false_
    intro k hk
    exact anchor_disjoint ((hit_merge _ _ _).mp hk.1).1 ((hit_merge _ _ _).mp hk.2).1
  have h₀ := (density_hit (primary_valid.merge hw)).union
    (density_hit (secondary_valid.merge hw)) h
  rw [sub_zero] at h₀
  convert h₀ using 1
  funext k
  apply propext
  simp only [hit_merge,anchors]
  tauto

def afterAnchors (w : Pair) (k : ℕ) := hit w k ∧ ¬ anchors k

theorem after_density {w : Pair} (hw : valid w) : Density (afterAnchors w) (net w : ℝ) := by
  unfold net
  rw [Rat.cast_sub,Rat.cast_add]
  apply ((density_hit hw).sub (overlap_density hw)).congr
  intro X
  have h : picked (hit w) X =
      picked (afterAnchors w) X ∪ picked (fun k => anchors k ∧ hit w k) X := by
    ext i
    simp only [mem_picked,mem_union,afterAnchors]
    grind
  have hd : Disjoint (picked (afterAnchors w) X) (picked (fun k => anchors k ∧ hit w k) X) := by
    exact disjoint_left.mpr fun i hi hj =>
      (mem_picked.mp hi).2.2 (mem_picked.mp hj).2.1
  change freq _ _ - freq _ _ = _
  unfold freq
  rw [h,card_union_of_disjoint hd, Nat.cast_add,add_div,add_sub_cancel_right]

theorem freq_le (B X : ℕ) :
    freq (initial B) X ≤ freq anchors X +
      ∑ i ∈ idx B, freq (afterAnchors (entry i)) X := by
  have hs : picked (initial B) X ⊆ picked anchors X ∪
      (idx B).biUnion (fun i => picked (afterAnchors (entry i)) X) := by
    intro k hk
    obtain ⟨hi,i,hj,hh⟩ := mem_picked.mp hk
    by_cases hp : anchors k
    · exact mem_union_left _ (mem_picked.mpr ⟨hi,hp⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hj,mem_picked.mpr ⟨hi,hh,hp⟩⟩)
  unfold freq
  rw [← sum_div,← add_div,← Nat.cast_sum,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _))

theorem initial_upper {B : ℕ} {c : ℝ} (hc : Density (initial B) c) (hB : 30 ≤ B) :
    c ≤ 1184935/1000000000 := by
  have h := tendsto_finsetSum (f := fun i => freq (afterAnchors (entry i)))
    (a := fun i => (net (entry i):ℝ)) (idx B) (fun i hi => after_density (valid_idx hi))
  have hl := le_of_tendsto_of_tendsto hc (anchor_density.add h)
    (Eventually.of_forall (freq_le B))
  apply hl.trans
  have he := cost_bound B hB
  rw [idx, sum_sigma]
  simpa only [entry,sumCost,Rat.cast_add,Rat.cast_sum] using he

theorem freq_mono {P Q : ℕ → Prop} (h : ∀ k, P k → Q k) (X : ℕ) : freq P X ≤ freq Q X := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  exact mem_picked.mpr ⟨(mem_picked.mp hi).1,h i (mem_picked.mp hi).2⟩

def tailDegrees (B X : ℕ) :=
  (Ioc B X).biUnion fun n => (range X.succ).filter fun k => k ≠ 0 ∧ n^2 ∣ k

theorem tail_count (B X : ℕ) :
    ((tailDegrees B X).card:ℝ) ≤ X * (2/((B:ℝ)+1)) := by
  calc
    _ ≤ ∑ n ∈ Ioc B X, ((X/n^2:ℕ):ℝ) := by
      rw [← Nat.cast_sum]
      apply Nat.cast_le.mpr
      simp_rw [← Nat.card_multiples']
      exact card_biUnion_le
    _ ≤ ∑ n ∈ Ioc B X, (X:ℝ) * (1/(n:ℝ)^2) := by
      apply sum_le_sum
      intro n _
      rw [← mul_div_assoc,mul_one,← Nat.cast_pow]
      exact Nat.cast_div_le
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (inverse_sq_tail B X) (by positivity)

theorem close_to_initial (B X : ℕ) (hX : 0 < X) :
    freq pattern X ≤ freq (initial B) X + 2 / ((B:ℝ)+1) := by
  have hs : picked pattern X ⊆ picked (initial B) X ∪ tailDegrees B X := by
    intro k hk
    obtain ⟨hi,h⟩ := mem_picked.mp hk
    obtain ⟨d,e,hh,hr⟩ := pattern_to_pair h
    rcases le_or_gt d B with hB|hB
    · exact mem_union_left _ (mem_picked.mpr ⟨hi,⟨d,e⟩,mem_idx.mpr ⟨hB,hh⟩,hr⟩)
    · obtain ⟨hp,hk⟩ := mem_Icc.mp hi
      have ht : (d^2+e^2)^2 ∣ k := Nat.modEq_zero_iff_dvd.mp hr.2.1
      have hn : B < d^2+e^2 :=
        lt_of_lt_of_le hB ((Nat.le_self_pow (by decide : 2 ≠ 0) d).trans (Nat.le_add_right _ _))
      have hnn : d^2+e^2 ≤ k := Nat.le_of_dvd hp (dvd_trans (dvd_pow_self _ (by decide)) ht)
      apply mem_union_right
      exact mem_biUnion.mpr ⟨d^2+e^2,mem_Ioc.mpr ⟨hn,hnn.trans hk⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,ht⟩⟩
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have htt : ((picked pattern X).card:ℝ) ≤ ((picked (initial B) X).card:ℝ) +
      ((tailDegrees B X).card:ℝ) := by exact_mod_cast hc
  unfold freq
  apply le_trans (div_le_div_of_nonneg_right
    (htt.trans (add_le_add_right (tail_count B X) _)) (by positivity))
  rw [add_div,mul_div_cancel_left₀ _ (by positivity)]

theorem full_density : ∃ c : ℝ, Density pattern c ∧ c ≤ 1184935/1000000000 := by
  choose f hf using fun B => covers_density (idx B) entry (fun _ hi => valid_idx hi)
  have mono : Monotone f := by
    intro i j hij
    apply le_of_tendsto_of_tendsto (hf i) (hf j)
    refine Eventually.of_forall (freq_mono ?_)
    rintro k ⟨w,hw,hh⟩
    obtain ⟨hle,hp⟩ := mem_idx.mp hw
    exact ⟨w,mem_idx.mpr ⟨hle.trans hij,hp⟩,hh⟩
  have hub : ∀ B, f B ≤ 1184935/1000000000 := fun B =>
    (mono (le_max_left B 30)).trans (initial_upper (hf (max B 30)) (le_max_right _ _))
  have ht := tendsto_atTop_ciSup mono
    (show BddAbove (Set.range f) from ⟨_,Set.forall_mem_range.mpr hub⟩)
  refine ⟨⨆ i, f i,?_,ciSup_le hub⟩
  have hn : Tendsto (fun B : ℕ => (B:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun B : ℕ => (B:ℝ))
      (fun B => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht' := ht.add ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop hn)
  rw [add_zero] at ht'
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨B,hB⟩ := (ht.eventually_const_lt hr).exists
    filter_upwards [(hf B).eventually_const_lt hB] with X hX
    exact hX.trans_le (freq_mono (fun _ => initial_sub (B:=B)) X)
  · intro r hr
    obtain ⟨B,hB⟩ := (ht'.eventually_lt_const hr).exists
    have h := (hf B).add (tendsto_const_nhds (x:=2/((B:ℝ)+1)))
    filter_upwards [h.eventually_lt_const hB,eventually_gt_atTop 0] with X hX hx
    exact (close_to_initial B X hx).trans_lt hX

theorem full_upper :
    limsup (fun X : ℕ =>
      (((Icc 1 X).filter (fun k => ∃ a, Pythagorean k a)).card:ℝ)/X) atTop <
      1185 / 1000000 := by
  obtain ⟨c,hc,hu⟩ := full_density
  change limsup (freq pattern) atTop < _
  rw [hc.limsup_eq]
  exact hu.trans_lt (by norm_num)

end MooreDensity.DetBox.Full
end
