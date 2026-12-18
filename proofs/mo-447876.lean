import OMAStatements.S_mo_447876

open OMA.S_mo_447876

theorem OMA.r {X Y z τ : ℂ} (f g : ℤ × ℤ × ℤ × ℤ → _)
    (h : ∀ k, summand X Y k = summand z τ (f k))
    (l : ∀ k, g (f k) = k := by simp)
    (r : ∀ k, f (g k) = k := by simp) : theta X Y = theta z τ :=
  (tsum_congr h).trans (Equiv.tsum_eq ⟨f, g, l, r⟩ _)

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_447876.main := by
  intro z τ hz hτ
  refine ⟨r (fun (a, b, c, d) => (a, c, b, d)) (fun (a, b, c, d) => (a, c, b, d)) ?_,
    r (fun (a, b, c, d) => (-a, -b, c, d)) (fun (a, b, c, d) => (-a, -b, c, d)) ?_,
    r (fun (a, b, c, d) => (-a, b, -c, d)) (fun (a, b, c, d) => (-a, b, -c, d)) ?_,
    r (fun (a, b, c, d) => (a, b, a + c, b + d)) (fun (a, b, c, d) => (a, b, c - a, d - b)) ?_,
    r (fun (a, b, c, d) => (a, a + b, c, c + d)) (fun (a, b, c, d) => (a, b - a, c, d - c)) ?_,
    r (fun (a, b, c, d) => (c, d, -a, -b)) (fun (a, b, c, d) => (-c, -d, a, b)) ?_,
    r (fun (a, b, c, d) => (b, -a, d, -c)) (fun (a, b, c, d) => (-b, a, -d, c)) ?_⟩ <;>
  (intro
   simp [summand, Complex.normSq_apply]
   field_simp
   ring)
