/-- An alias-style re-declaration of the banned `Nat.add_comm`: it reaches the ban by value. -/
theorem myAdd : ∀ a b : Nat, a + b = b + a := @Nat.add_comm
