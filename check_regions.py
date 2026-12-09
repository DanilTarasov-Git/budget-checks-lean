"""Check proposed price cells independently of the search's branching logic."""


def triangle(n):
    # Number of nonnegative integer pairs whose sum is at most n.
    return (n + 1) * (n + 2) // 2 if n >= 0 else 0


def volume(bounds):
    (xl, xu), (yl, yu), (sl, su) = bounds
    width, height = xu - xl + 1, yu - yl + 1

    def through(total):
        n = total - xl - yl
        return (
            triangle(n)
            - triangle(n - width)
            - triangle(n - height)
            + triangle(n - width - height)
        )

    return through(su) - through(sl - 1)


def verify_cell(order, budget, keys, ranges, bounds, winners):
    """Check all prefix decisions by extrema, then return the cell's lattice size."""
    (xl, xu), (yl, yu), (sl, su) = bounds
    for (lo, hi), (start, stop) in zip(bounds[:2], ranges):
        assert start <= lo <= hi <= stop
    size = volume(bounds)
    assert sl <= su and size > 0
    limits = {
        (False, False): (0, 0),
        (True, False): (max(xl, sl - yu), min(xu, su - yl)),
        (False, True): (max(yl, sl - xu), min(yu, su - xl)),
        (True, True): (max(sl, xl + yl), min(su, xu + yu)),
    }
    selected = set(winners)
    assert len(selected) == len(winners)
    assert selected <= {p.id for p in order}
    variable = set(keys)
    fixed_cost = 0
    prior = set()
    for p in order:
        include_x = keys[0] in prior or p.id == keys[0]
        include_y = len(keys) == 2 and (keys[1] in prior or p.id == keys[1])
        lo, hi = limits[include_x, include_y]
        constant = fixed_cost + (0 if p.id in variable else p.cost)
        if p.id in selected:
            assert constant + hi <= budget
            fixed_cost = constant
            prior.add(p.id)
        else:
            assert constant + lo > budget
    return size
