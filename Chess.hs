import Data.Map.Strict as Map
import Data.Maybe as Maybe
import Data.List
import Data.Char
import Data.Ord (comparing)

data Color = Black | White deriving (Eq, Show)
data PieceName = King | Queen | Rook | Knight | Bishop | Pawn deriving Eq
data Piece = Piece Color PieceName deriving Eq
type Position = (Int, Int) --y/x coordinates
type Board = Map Position Piece

other White = Black
other Black = White

color (Piece c _) = c

startBoard::Board --the initial setting of the game
startBoard = Map.fromList (row1 ++ row2 ++ row7 ++ row8) where
    row1 = [((0,0), Piece White Rook), ((0,1), Piece White Knight), ((0,2), Piece White Bishop), ((0,3), Piece White Queen), ((0,4), Piece White King), ((0,5), Piece White Bishop), ((0,6), Piece White Knight), ((0,7), Piece White Rook)]
    row2 = [((1,0), Piece White Pawn), ((1,1), Piece White Pawn),   ((1,2), Piece White Pawn),   ((1,3), Piece White Pawn),  ((1,4), Piece White Pawn), ((1,5), Piece White Pawn),   ((1,6), Piece White Pawn),   ((1,7), Piece White Pawn)]
    row7 = [((6,0), Piece Black Pawn), ((6,1), Piece Black Pawn),   ((6,2), Piece Black Pawn),   ((6,3), Piece Black Pawn),  ((6,4), Piece Black Pawn), ((6,5), Piece Black Pawn),   ((6,6), Piece Black Pawn),   ((6,7), Piece Black Pawn)]
    row8 = [((7,0), Piece Black Rook), ((7,1), Piece Black Knight), ((7,2), Piece Black Bishop), ((7,3), Piece Black Queen), ((7,4), Piece Black King), ((7,5), Piece Black Bishop), ((7,6), Piece Black Knight), ((7,7), Piece Black Rook)]



move::Piece -> Position -> Position -> Board -> Maybe Board
--moves a piece from origin to destination. Returns Nothing if the piece isn't at origin, or if the destination is out of bounds or blocked by a piece of the same color
move (Piece col name) origin destination board   
    | Map.lookup origin board /= Just (Piece col name) = Nothing --Piece is actually standing at its origin
    | ((Map.lookup destination board) >>= (\(Piece c _) -> Just c)) == Just col = Nothing --destination is not blocked from a piece of the same color
    | outOfBounds destination = Nothing
    | origin == destination = Nothing -- zugzwang
    | otherwise = Just (Map.insert destination piece $ Map.delete origin board) where 
        piece = if name == Pawn && fst destination == h then Piece col Queen else Piece col name --exchange a pawn for a queen if possible
        h = if col == White then 7 else 0
        outOfBounds (x, y) = (x < 0 || x > 7) || (y < 0 || y > 7)

winner::Board -> Maybe Color
winner board | numberOf (Piece White King) board == 0 = Just Black --if there is no white king, black has won
             | numberOf (Piece Black King) board == 0 = Just White --if there is no black king, white has won
             | otherwise = Nothing where --if both sides have a king, there is no winner
                numberOf::Piece -> Board -> Int
                numberOf piece board = Map.size $ Map.filter (==piece) board

castleKingside::Color -> Board -> Maybe Board
--returns Nothing if castle is not possible; the case where the King or Rook have already moved is not considered yet; not debugged; multiple castles possible
castleKingside col board = if isFree (h,5) && isFree (h,6) && not (check col board) then
    do --do block within the maybe monad
        board <- move (Piece col Rook) (h,7) (h,5) board
        move (Piece col King) (h,4) (h,6) board
    else Nothing where 
        h = if col == White then 0 else 7
        isFree pos = not $ underFire pos col board --not logically correct: pawns might be able to come straight, but this doesn't mean that the place is not free

castleQueenside::Color -> Board -> Maybe Board
castleQueenside col board = if isFree (h,1) && isFree (h,2) && isFree (h,3) && not (check col board) then
    do --do block within the maybe monad
        board <- move (Piece col Rook) (h,0) (h,3) board
        move (Piece col King) (h,4) (h,2) board
    else Nothing where 
        h = if col == White then 0 else 7
        isFree pos = not $ underFire pos col board

underFire::Position -> Color -> Board -> Bool
underFire pos player board = any (\b -> Just (other player) == do {piece <- Map.lookup pos b; Just $ color piece}) legalMovesWithoutRochade where
    legalMovesWithoutRochade = concat [moves (Piece col name) pos board | (pos, (Piece col name)) <- Map.assocs board, player == col] 
    --necessary to prevent the recursive loop legalmoves -> rochadeKingside -> underFire -> legalMoves -> ..
    --not correct for pawns.

check::Color -> Board -> Bool
check player board = any (\b -> winner b == Just (other player)) $ legalMovesWithoutRochade where
    legalMovesWithoutRochade = concat [moves (Piece col name) pos board | (pos, (Piece col name)) <- Map.assocs board, player == col] 

mate::Color -> Board -> Bool
mate player board = all (\b -> winner b == Just (other player)) $ legalMovesWithoutRochade where
    legalMovesWithoutRochade = concat [moves (Piece col name) pos board | (pos, (Piece col name)) <- Map.assocs board, player == col] 

moves::Piece -> Position -> Board -> [Board]
--doesn't itself care about outOfBounds (indirectly it does because of the catmaybes), only about pieces not hopping over one another (except Knight)
--doesn't include queen exchange or castling, which is done in seperate methods
moves (Piece col name) (i,j) board = Maybe.catMaybes $ Prelude.map (\destination -> move (Piece col name) (i,j) destination board) possibleMoves where
    possibleMoves::[Position]
    possibleMoves = case name of
        King -> [(i+m, j+n) | m <- [-1,0,1], n <- [-1,0,1], not (m==0 && n==0)]
        Queen -> diagonalUp ++ diagonalDown ++ horizontal ++ vertical
        Rook -> horizontal ++ vertical
        Knight -> [(i+2, j+1), (i+1, j+2), (i-1,j+2), (i-2,j+1), (i+2,j-1), (i+1,j-2), (i-2,j-1), (i-1,j-2)]
        Bishop -> diagonalUp ++ diagonalDown
        Pawn -> Maybe.catMaybes [firstForward, secondForward, hitLeft, hitRight]

    firstForward = if Map.lookup forw1 board == Nothing then Just forw1 else Nothing
    secondForward = if Map.lookup forw1 board == Nothing && Map.lookup forw2 board == Nothing && starting then Just forw2 else Nothing
    starting = if col == White then i == 1 else i == 6 -- is it allowed for a pawn to walk two steps

    forw1 = if col == White then (i+1,j) else (i-1,j)
    forw2 = if col == White then (i+2,j) else (i-2,j)

    hitLeft = case Map.lookup hitl board of Just (Piece othCol _) -> Just hitl; _ -> Nothing
    hitRight = case Map.lookup hitr board of Just (Piece othCol _) -> Just hitr; _ -> Nothing
    hitr = if col == White then (i+1,j+1) else (i-1,j+1)
    hitl = if col == White then (i+1,j-1) else (i-1,j-1)
    othCol = other col

    diagonalUp = (untilCollision [(i+k,j+k) | k<-[1..7]]) ++ (untilCollision [(i-k, j-k) | k<-[1..7]])
    diagonalDown = (untilCollision [(i+k,j-k) | k<-[1..7]]) ++ (untilCollision [(i-k, j+k) | k<-[1..7]])
    horizontal = (untilCollision [(i+k,j) | k<-[1..7]]) ++ (untilCollision [(i-k,j) | k<-[1..7]])
    vertical = (untilCollision [(i,j+k) | k<-[1..7]]) ++ (untilCollision [(i,j-k) | k<-[1..7]])

    untilCollision::[Position] -> [Position]
    untilCollision (p:ps) = case Map.lookup p board of
        Nothing -> p : (untilCollision ps)
        Just (Piece c _) -> if c==col then [] else [p]
    untilCollision [] = []


legalMoves::Board -> Color -> [Board]
--possible inefficiency: concat; rochade and exchanging pawns for queen not considered
legalMoves board player = castle ++ concat [moves (Piece col name) pos board | (pos, (Piece col name)) <- Map.assocs board, col==player] where
    castle = Maybe.catMaybes [castleKingside player board, castleQueenside player board]

heuristic::Board -> Int
--Black wants a high value, White wants a low value
heuristic board = sum [value pos piece | (pos, piece) <- Map.assocs board] where
        value (i,j) (Piece col x) = if col == White then -val else val where
            val = case x of
                King -> 10000
                Queen -> 900
                Rook -> 500
                Knight -> 300
                Bishop -> 300
                Pawn -> 100 + (if col == White then 2*i else 14-2*i) - abs (4-j) --pawns which are further forward are generally better; pawns should advance centered


alphaBeta::Int -> Color -> (Int, Int) -> Board -> Int --improved minMax algorithm according to wikipedia
alphaBeta 0 player (a, b) board = heuristic board
alphaBeta depth player (a, b) board = if player == Black then traverseMax (-1000000) a sortedMoves else traverseMin b 1000000 sortedMoves where
    traverseMax val alpha (x:xs) = let -- go through all possible moves and subsequently update alpha and val
        v = max val (alphaBeta (depth-1) Black (alpha, b) x)
        alpha' = max alpha v in 
            if alpha' >= b then v -- beta cutoff
            else traverseMax v alpha' xs
    traverseMax val _ [] = val -- if the moves have been traversed, return val
    traverseMin val beta (x:xs) = let 
        v = min val (alphaBeta (depth-1) White (a, beta) x)
        beta' = min beta v in
            if a >= beta' then v -- alpha cutoff
            else traverseMin v beta' xs
    traverseMin val _ [] = val

    sortedMoves = (if player == White then sortOn (\x -> -heuristic x) else sortOn heuristic) $ legalMoves board player -- should all values be taken?


computerMove::Color -> Board -> Int -> Board
computerMove player board depth = (if player == Black then Data.List.maximumBy else Data.List.minimumBy)(comparing (alphaBeta (depth-1) (other player) (-1000000, 1000000))) (legalMoves board player)



-- above is the back-end, below is the front end

instance Show Piece where
    show piece = case piece of
        Piece Black King -> "♔ "
        Piece Black Queen -> "♕ "
        Piece Black Rook -> "♖ "
        Piece Black Knight -> "♘ "
        Piece Black Bishop -> "♗ "
        Piece Black Pawn -> "♙ "
        Piece White King -> "♚ "
        Piece White Queen -> "♛ "
        Piece White Rook -> "♜ "
        Piece White Knight -> "♞ "
        Piece White Bishop -> "♝ "
        Piece White Pawn -> "♟ "        

toString::Board -> String
toString board = (concat [line n | n <- [8,7..1]]) ++ letters where
    line n =  "\n  " ++ [intToDigit n] ++ " " ++ concat [case Map.lookup (n-1,k) board of Nothing -> if even (n+k) then "■ " else "□ "; Just x -> show x | k <- [0..7]]
    letters = "\n    A B C D E F G H"

showPosition::Position -> String
showPosition (i,j) = (chr $ ord 'A' + j) : show (i+1)

readPosition::String -> Maybe Position
readPosition (letter:digit:_) 
    | ord letter > ord 'H' || ord letter < ord 'A' = Nothing
    | not $ isDigit digit || digitToInt digit > 8 || digitToInt digit < 1 = Nothing
    | otherwise = Just ((digitToInt digit)-1, ord letter - ord 'A')
readPosition _ = Nothing

readMove::String -> Maybe (Position, Position)
readMove str = do
    origin <- readPosition str
    destination <- readPosition $ tail $ tail $ tail str
    return (origin, destination)

userMove::Board -> Color -> IO Board
userMove board player = do
    input <- prompt "Choose your move [i.e. D4 H8, A1 B2, C KS, C QS or q to quit]: "
    if [] == input then retry "Parse error: Please enter a valid move." else do
    if head input == 'q' then error "Okay, quitting.." else do
    let castle = case input of {
        "C KS" -> Just $ maybeRetry "Castle Kingside not possible." (castleKingside player board);
        "C QS" -> Just $ maybeRetry "Castle Queenside not possible." (castleQueenside player board);
        _ -> Nothing}
    if isJust castle then fromJust castle else
        case readMove input of
        Nothing -> retry "Parse error: Please enter valid move."
        Just (origin, destination) -> maybeRetry "Illegal move. Please enter a legal move." $ do 
            piece <- Map.lookup origin board --look for the piece to be moved
            b <- move piece origin destination board --perform the move
            if elem b (legalMoves board player) then Just b else Nothing --check if the move was legal
    where
        retry::String -> IO Board
        retry errorMessage = do {putStrLn errorMessage; userMove board player} --print the error message and make another request via usermove
        maybeRetry::String -> Maybe Board -> IO Board
        maybeRetry errmsg res = case res of
            Nothing -> retry errmsg
            Just x -> return x

play::Board -> Int -> Color -> IO ()
play board depth player = do
    board <- userMove board player
    putStrLn "Your move:"
    putStrLn $ toString board
    if winner board == Just player
    then putStrLn "Congratulations! You won!" else do
    board <- return $ computerMove (other player) board depth
    putStrLn ("Win estimate: " ++ (show $ (alphaBeta (depth-1) White (-1000000, 1000000) board)))
    putStrLn ("Number of possible moves for the computer: " ++ (show $ length $ legalMoves board $ other player))
    putStrLn "Computer move:"
    putStrLn $ toString board
    if winner board == Just (other player) then putStrLn "You Lost :(" 
    else play board depth player
    
main:: IO ()
main = playAgainstUser

prompt::String -> IO String
prompt question = do
    putStrLn question
    getLine

playAgainstUser:: IO ()
playAgainstUser = do
    putStrLn "*** CHESS ***"
    depth <- fmap (\s -> (read s)::Int) $ prompt "Choose difficulty [1|2|3|4]:"
    player <- do {res <- fmap head $ prompt "Which color do you want to play? [b|w]:"; return (if res == 'w' then White else Black)}
    board <- return startBoard
    putStrLn $ toString board
    if player == White then putStrLn "You play White. You begin." else do 
        putStrLn "You play Black. The Computer begins."
        board <- return $ computerMove (other player) board depth
        putStrLn "Computer move:"
        putStrLn $ toString board
    
    play board depth player
    choice <- prompt "Do you want to play again? [y|n]:"
    if head choice == 'y' then playAgainstUser else return ()



compVsComp::(Board -> Board) -> (Board -> Board) -> IO ()
compVsComp white black = match white black White startBoard

cvc::Int -> Int -> IO ()
cvc w b = compVsComp (\board -> computerMove White board w) (\board -> computerMove Black board b) 

match::(Board -> Board) -> (Board -> Board) -> Color -> Board -> IO ()
match whitePlayer blackPlayer currentPlayer board = do
    board <- return $ (if currentPlayer == White then whitePlayer else blackPlayer) board
    putStrLn (show currentPlayer ++ "'s move:")
    putStrLn $ toString $ board
    if winner board == Just currentPlayer
    then putStrLn (show currentPlayer ++ " has won") 
    else match whitePlayer blackPlayer (other currentPlayer) board
