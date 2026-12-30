import SharpSpacing

/-! A cubic gap for degrees equal to or one above a prime power. -/
namespace SharpMoore
open SimpleGraph MooreGap

theorem pp_split {P p m z M : ℕ} (hp : p.Prime) (he : P = p^m)
    (hz : 0 < z) (hd : z ∣ P*M) :
    ∃ r s b : ℕ, P = r*s ∧ z = r*b ∧ b ∣ M ∧ (r ∣ s ∨ s ∣ r) := by
  let r := z.gcd P
  let b := z/r
  let s := P/r
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ hz
  have h1 : r*b = z := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h2 : r*s = P := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : b.Coprime s := Nat.coprime_div_gcd_div_gcd hr
  have hh : b ∣ s*M := Nat.dvd_of_mul_dvd_mul_left hr (by rw [h1,← mul_assoc,h2]; exact hd)
  refine ⟨r,s,b,h2.symm,h1.symm,hc.dvd_of_dvd_mul_left hh,?_⟩
  have hd1 : r ∣ p^m := by rw [← he,← h2]; exact dvd_mul_right _ _
  have hd2 : s ∣ p^m := by rw [← he,← h2]; exact dvd_mul_left _ _
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp hd1
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp hd2
  rw [hi,hj]
  rcases le_total i j with h|h
  · exact Or.inl (Nat.pow_dvd_pow _ h)
  · exact Or.inr (Nat.pow_dvd_pow _ h)

theorem pp_cubic {x q u h : ℕ} (hh : x*q^2 ≤ h^3)
    (hb : q ≤ x*u^3) : q ≤ h*u := by
  by_contra! e
  have he := Nat.pow_lt_pow_left e (by decide : 3 ≠ 0)
  rw [mul_pow] at he
  linarith only [he,Nat.mul_le_mul_right (q^2) hb,Nat.mul_le_mul_right (u^3) hh]

theorem pp_transfer {v x q u : ℕ} (he : v = q+u ∨ v+u=q) :
    ∃ i j, x*q^2 + v*i = x*u^2 + v*j := by
  rcases he with he|he
  · exact ⟨x*u,x*q,by rw [he]; ring⟩
  · exact ⟨0,x*(q+u),by rw [← he]; ring⟩

theorem pp_transfer_plus {v x q u : ℕ} (he : v=q+u ∨ v+u=q)
    (hd : v ∣ x*q^2+1) : v ≤ x*u^2+1 := by
  obtain ⟨i,j,hij⟩ := pp_transfer (x := x) he
  apply Nat.le_of_dvd (by omega)
  apply (Nat.dvd_add_iff_left (dvd_mul_right v j)).mpr
  rw [show x*u^2+1+v*j=x*q^2+1+v*i by omega]
  exact dvd_add hd (dvd_mul_right _ _)

theorem pp_transfer_minus {v x q u M : ℕ} (he : v=q+u ∨ v+u=q)
    (hm : M+1=x*q^2) (hd : v ∣ M) (hu : 1 ≤ u) (hx : 1 ≤ x) :
    (x=1 ∧ u=1) ∨ v+1 ≤ x*u^2 := by
  obtain ⟨i,j,hij⟩ := pp_transfer (x := x) he
  have h1 : x ≤ x*u^2 := Nat.le_mul_of_pos_right x (by positivity)
  have h2 : u ≤ x*u^2 := by nlinarith [Nat.mul_le_mul_right (u^2) hx]
  by_cases hn : x*u^2 ≤ 1
  · exact Or.inl ⟨by omega,by omega⟩
  have hc : v ∣ x*u^2-1 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right v j)).mpr
    rw [show x*u^2-1+v*j=M+v*i by omega]
    exact dvd_add hd (dvd_mul_right _ _)
  have := Nat.le_of_dvd (by omega) hc
  exact Or.inr (by omega)

theorem pp_below_plus {x q u b h : ℕ} (hx : 1 ≤ x) (hu : 1 ≤ u)
    (he : b+u=q) (hd : b ∣ x*q^2+1) (hh : x*q^2 ≤ h^3) :
    q ≤ (h+1)*u := by
  have h1 := pp_transfer_plus (Or.inr he) hd
  have h2 : 1 ≤ x*u^2 := by exact Nat.mul_pos hx (Nat.pow_pos hu)
  have h3 : b ≤ 2*x*u^3 := by
    nlinarith [Nat.mul_le_mul_left (x*u^2) hu]
  have h4 : b^3 ≤ x*q^2*u^2 := by
    rw [← he]
    linarith only [Nat.mul_le_mul_right (b^2) h1,Nat.mul_le_mul_right b h3,
      Nat.zero_le (x*u^4)]
  have h5 : b ≤ h*u := by
    by_contra! w
    have hw := Nat.pow_lt_pow_left w (by decide : 3 ≠ 0)
    rw [mul_pow] at hw
    have he' := Nat.mul_le_mul_right (u^2) hh
    linarith only [hw,h4,he',Nat.mul_le_mul_left (h^3*u^2) hu]
  rw [add_mul,one_mul]
  omega

theorem pp_below_minus {x q u b h M : ℕ} (hx : 1 ≤ x) (hu : 1 ≤ u)
    (he : b+u=q) (hm : M+1=x*q^2) (hd : b ∣ M) (hh : x*q^2 ≤ h^3) :
    x = 1 ∧ u = 1 ∨ q ≤ h*u := by
  rcases pp_transfer_minus (Or.inr he) hm hd hu hx with ha|ha
  · exact Or.inl ha
  have h1 : 1 ≤ x*u^2 := by exact Nat.mul_pos hx (Nat.pow_pos hu)
  right
  apply pp_cubic hh
  nlinarith [Nat.mul_le_mul_right (u-1) h1,
    congrArg (x*u^2 * ·) (Nat.sub_add_cancel hu)]

theorem pp_large_r {x q b h k M : ℕ} (hx : 1 ≤ x) (hb : b < q)
    (hd : b ∣ M) (hh : x*q^2 ≤ h^3)
    (hp : k=x*q^2 ∧ M+1=k ∨ k=x*q^2+1 ∧ M=k) :
    (k=q^2 ∧ x*q*b+q=k) ∨ k+1 ≤ (h+1)*(k-x*q*b) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hb.le
  have hu' : 1 ≤ u := by omega
  rcases hp with ⟨hk,hm⟩|⟨hk,hm⟩
  · rw [hk] at hm
    rcases pp_below_minus hx hu' hu.symm hm hd hh with ⟨rfl,rfl⟩|ha
    · left
      rw [hk,hu]
      constructor <;> ring
    right
    have he : k-x*q*b = x*q*u := by
      have hf : k=x*q*b+x*q*u := by rw [hk,hu]; ring
      omega
    rw [he,hk]
    have hq : 0 < q := by omega
    have ht : 0 < x*q*u := by positivity
    linarith only [Nat.mul_le_mul_left (x*q) ha,ht]
  · rw [hm,hk] at hd
    have ha := pp_below_plus hx hu' hu.symm hd hh
    right
    have he : k-x*q*b = x*q*u+1 := by
      have hf : k=x*q*b+x*q*u+1 := by rw [hk,hu]; ring
      omega
    have hh' : 1 ≤ h := by
      by_contra! he'
      rw [show h=0 by omega] at hh
      have hq : 0 < q := by omega
      have ht : 0 < x*q^2 := by positivity
      norm_num at hh
      omega
    rw [he,hk]
    linarith only [Nat.mul_le_mul_left (x*q) ha,hh']

theorem pp_small_r {x q b c h k M : ℕ} (hx : 1 ≤ x) (hq : 0 < q)
    (he : M = b*c) (hbc : q*b < M) (hh : x*q^2 ≤ h^3)
    (hp : k=x*q^2 ∧ M+1=k ∨ k=x*q^2+1 ∧ M=k) :
    (k=q^2 ∧ q*b+q=k) ∨ x*q^2+1 ≤ (h+1)*(k-q*b) := by
  have hc : q < c := Nat.lt_of_mul_lt_mul_right (show q*b < c*b by rw [mul_comm c,← he]; exact hbc)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hc.le
  have hu' : 1 ≤ u := by omega
  have hd : c ∣ M := ⟨b,by rw [he,mul_comm]⟩
  have hk : 1 ≤ k := by omega
  have hh' : 1 ≤ h := by
    by_contra! he'
    rw [show h=0 by omega] at hh
    have ht : 0 < x*q^2 := by positivity
    norm_num at hh
    omega
  have hw : (x=1 ∧ u=1 ∧ M+1=k ∧ k=x*q^2) ∨ q ≤ h*u := by
    rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩
    · rcases pp_transfer_minus (Or.inl hu) (h2.trans h1) hd hu' hx with ⟨h3,h4⟩|ht
      · exact Or.inl ⟨h3,h4,h2,h1⟩
      right
      apply pp_cubic hh
      have h3 : x*u^2 ≤ x*u^3 := by nlinarith [Nat.mul_le_mul_left (x*u^2) hu']
      omega
    · rw [h2,h1] at hd
      have ht := pp_transfer_plus (Or.inl hu) hd
      right
      apply pp_cubic hh
      have h3 : x*u^2 ≤ x*u^3 := by nlinarith [Nat.mul_le_mul_left (x*u^2) hu']
      omega
  rcases hw with ⟨hx',hu'',h1,h2⟩|ht
  · left
    have hk' : k=q^2 := by rw [h2,hx',one_mul]
    have hw : b+1=q := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < c)
      rw [hu,hu''] at he ⊢
      nlinarith
    exact ⟨hk',by nlinarith⟩
  right
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < c)
  have hm : k-q*b + q*b = k := Nat.sub_add_cancel (by omega)
  have ht' : (k-q*b)*c + q*M = k*c := by
    rw [he,← mul_assoc q b c]
    nlinarith only [congrArg (· * c) hm]
  rw [mul_assoc (h+1)]
  rcases hp with ⟨h0,h1⟩|⟨h0,h1⟩
  · have ht'' : (k-q*b)*c = k*u+q := by
      rw [hu] at ht' ⊢
      nlinarith [congrArg (q * ·) h1]
    rw [ht'',hu,← h0]
    linarith only [Nat.mul_le_mul_left (h*u-q) hk, Nat.sub_add_cancel ht,
      congrArg (k * ·) (Nat.sub_add_cancel ht), Nat.mul_le_mul_left (u+q) hh']
  · have ht'' : (k-q*b)*c = k*u := by rw [h1,hu] at ht'; rw [hu]; nlinarith
    rw [ht'',hu,← h0]
    linarith only [Nat.mul_le_mul_left k ht]

theorem pp_deficit {P p m h k z M : ℕ} (hp : p.Prime) (he : P = p^m)
    (hk : k=P ∧ M+1=k ∨ k=P+1 ∧ M=k) (hz : 0 < z) (hu : z < k-1)
    (hd : z ∣ P*M) (hh : P ≤ h^3) :
    (∃ q : ℕ, k=q^2 ∧ z+q=k) ∨ P+1 ≤ (h+1)*(k-z) := by
  obtain ⟨r,s,b,hr,hb,hd',hs⟩ := pp_split hp he hz hd
  have hz' : r*b < r*s := by omega
  have hr' : 0 < r := Nat.pos_of_ne_zero (by intro e; simp [e] at hz')
  have hb' : b < s := Nat.lt_of_mul_lt_mul_left hz'
  rcases hs with ⟨x,hx⟩|⟨x,hx⟩
  · obtain ⟨c,hc⟩ := hd'
    have hx' : 1 ≤ x := by
      by_contra! h
      simp [show x=0 by omega] at hx
      omega
    have h0 : P = x*r^2 := by rw [hr,hx]; ring
    have ht := pp_small_r (x := x) hx' hr' hc (by omega)
      (h0 ▸ hh : x*r^2 ≤ h^3) (k := k) (by omega)
    rcases ht with h|h
    · exact Or.inl ⟨r,h.1,by omega⟩
    · right
      rw [hb,h0]
      exact h
  · have hx' : 1 ≤ x := by
      by_contra! h
      simp [show x=0 by omega] at hx
      omega
    have h0 : P = x*s^2 := by rw [hr,hx]; ring
    have he' : z = x*s*b := by rw [hb,hx]; ring
    have ht := pp_large_r (x := x) hx' hb' hd' (h0 ▸ hh : x*s^2 ≤ h^3)
      (k := k) (by omega)
    rcases ht with h|h
    · exact Or.inl ⟨s,h.1,by omega⟩
    · right
      rw [he']
      exact le_trans (by omega) h

theorem power_spacing {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hd : 17 ≤ k) (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    {p m P h : ℕ} (hp : p.Prime) (he : P = p^m)
    (hk : k=P ∨ k=P+1) (hh : P ≤ h^3)
    (hn : Fintype.card V+2 < 2*k^2) :
    (∃ q : ℕ, k=q^2 ∧ Fintype.card V+2*q = 2*k^2) ∨
    (h+1)*Fintype.card V + 2*(P+1) ≤ (h+1)*(2*k^2) := by
  have hk' : k*(k-1)+k = k^2 := by
    nlinarith [congrArg (k * ·) (Nat.sub_add_cancel (by omega : 1 ≤ k))]
  by_cases hbig : 2*(k*(k-1)) < Fintype.card V
  · obtain ⟨z,hz,hu,hdiv,ho⟩ := order_spectrum G k hd hg hs hbig
    have h0 : ∃ M, (k=P ∧ M+1=k ∨ k=P+1 ∧ M=k) ∧ z ∣ P*M := by
      rcases hk with e|e
      · exact ⟨k-1,by omega,by rw [← e]; exact hdiv⟩
      · exact ⟨k,by omega,by rw [show P=k-1 by omega,mul_comm]; exact hdiv⟩
    obtain ⟨M,hm,ht⟩ := h0
    rcases pp_deficit hp he hm hz (by omega) ht hh with ⟨q,h1,h2⟩|e
    · exact Or.inl ⟨q,h1,by omega⟩
    · right
      rw [ho,← hk']
      linarith only [e,congrArg ((h+1) * ·) (Nat.sub_add_cancel hu)]
  · right
    have hl : 1 ≤ h := by
      by_contra! e
      rw [show h=0 by omega] at hh
      norm_num at hh
      omega
    have hc : P+1 ≤ (h+1)*k := by nlinarith [show P ≤ k by omega]
    rw [← hk']
    linarith only [Nat.mul_le_mul_left (h+1) (le_of_not_gt hbig),hc]

#print axioms pp_split
#print axioms pp_cubic
#print axioms pp_transfer
#print axioms pp_transfer_plus
#print axioms pp_transfer_minus
#print axioms pp_below_plus
#print axioms pp_below_minus
#print axioms pp_large_r
#print axioms pp_small_r
#print axioms pp_deficit
#print axioms power_spacing

end SharpMoore
