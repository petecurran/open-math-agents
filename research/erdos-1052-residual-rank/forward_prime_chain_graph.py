"""Forward compressed prime sieve, keeping one representative of every deterministic cycle."""
from functools import cache

def product(parent, p):
    graph = []
    for options in parent:
        for residue in range(p):
            row = []
            for edge in options:
                if not residue or edge is None:
                    row.append(None)
                    continue
                target, word = edge
                value = residue
                for bit in word:
                    value = ((2048 if bit else 128)*value - 1) % p
                    if not value:
                        break
                row.append((target*p+value, word) if value else None)
            graph.append(row)
    return graph

def contract(graph):
    back = [[] for _ in graph]
    for v, row in enumerate(graph):
        for edge in row:
            if edge is not None:
                back[edge[0]].append(v)
    order = []
    seen = bytearray(len(graph))
    for v in range(len(graph)):
        if seen[v]:
            continue
        stack = [(v,0)]
        seen[v] = 1
        while stack:
            x,k = stack.pop()
            if k == 2:
                order.append(x)
                continue
            stack.append((x,k+1))
            edge = graph[x][k]
            if edge is not None and not seen[edge[0]]:
                seen[edge[0]] = 1
                stack.append((edge[0],0))
    groups = []
    ids = [-1]*len(graph)
    for v in reversed(order):
        if ids[v] >= 0:
            continue
        c = len(groups)
        ids[v] = c
        stack = [v]
        group = []
        while stack:
            x = stack.pop()
            group.append(x)
            for y in back[x]:
                if ids[y] == -1:
                    ids[y] = c
                    stack.append(y)
        groups.append(group)
    comp_rank = [0]*len(groups)
    for c in reversed(range(len(groups))):
        comp_rank[c] = max((1+comp_rank[ids[e[0]]] for x in groups[c] for e in graph[x]
                             if e is not None and ids[e[0]] != c),default=0)
    rank = [comp_rank[c] for c in ids]
    stay = [[e if e is not None and ids[e[0]]==ids[x] else None for e in row]
            for x,row in enumerate(graph)]
    anchors = {x for x,row in enumerate(stay) if all(e is not None for e in row)}
    branch_count = len(anchors)
    for group in groups:
        if any(e is not None for e in stay[group[0]]) and not any(v in anchors for v in group):
            anchors.add(min(group))
    dense = sorted(anchors)
    lookup = {v:i for i,v in enumerate(dense)}
    @cache
    def dist(v):
        if v in anchors or stay[v]==[None,None]:
            return 0
        return 1+dist(next(e[0] for e in stay[v] if e is not None))
    shortcuts = {}
    parent = []
    for v in dense:
        nextrow = []
        for h,edge in enumerate(stay[v]):
            if edge is None:
                nextrow.append(None)
                continue
            y,word = edge
            tail = bytearray()
            expanded = bytearray(word)
            while y not in anchors:
                (choice,nxt), = [(j,e) for j,e in enumerate(stay[y]) if e is not None]
                tail.append(choice)
                y,bits = nxt
                expanded.extend(bits)
            shortcuts[v,h] = y,bytes(tail)
            nextrow.append((lookup[y],bytes(expanded)))
        parent.append(nextrow)
    return parent, rank, [dist(v) for v in range(len(graph))], dense, shortcuts, branch_count

if __name__ == '__main__':
    import sys
    parent = [[(0,b'\x00'),(0,b'\x01')]]
    for p in [7,11,13,17,19,23,29,31,37]:
        graph = product(parent,p)
        parent,_,_,dense,_,branches = contract(graph)
        maxword = max((len(e[1]) for row in parent for e in row if e is not None),default=0)
        print(p,len(graph),len(dense),branches,len(dense)-branches,maxword,flush=True)
        if p==int(sys.argv[1]):
            break
