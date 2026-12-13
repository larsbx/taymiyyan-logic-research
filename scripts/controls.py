"""Independent finite factor-consistency and underdetermination oracle."""
from itertools import product

def factor_consistent(features, observations):
    bindings = {}
    for x, ruling in observations:
        feature = features[x]
        if feature in bindings and bindings[feature] != ruling:
            return False
        bindings[feature] = ruling
    return True

def main():
    checked = 0
    for features in product(range(2), repeat=3):
        for rulings in product(range(2), repeat=3):
            observations = list(enumerate(rulings))
            expected = any(all(extension[features[x]] == r for x, r in observations)
                           for extension in product(range(2), repeat=2))
            assert factor_consistent(features, observations) == expected
            checked += 1
    observed = [(0, True), (1, False)]
    # Two partitions predict opposite values at unobserved particular 2.
    first = [1, 0, 0]
    second = [1, 0, 1]
    assert factor_consistent(first, observed)
    assert factor_consistent(second, observed)
    assert first[2] != second[2]
    # Unattested feature: both possible consistent assignments are witnessed.
    features = [0, 0, 1]
    compatible = [f for f in product(range(2), repeat=2) if f[0] == 1]
    assert {f[features[2]] for f in compatible} == {0, 1}
    # Same feature, contradictory recorded observations.
    assert not factor_consistent([0, 0], [(0, 0), (1, 1)])
    print(f"{checked} complete finite consistency cases; 5 adversarial controls")

if __name__ == "__main__":
    main()
